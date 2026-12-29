"""Row-specific links for the reader's table, keyed to the two audited cells."""

from __future__ import annotations

import hashlib
from collections import defaultdict
from html.parser import HTMLParser
from pathlib import Path, PurePosixPath
import re

from scripts.classification_rules import _object_from_bytes
from scripts.final_validation_report_sections import _table_cells, section_four_result_table

DIRECTORY = Path("config/report_links")
REPORT = "FINAL_VALIDATION_REPORT.md"
MEMO = re.compile(r"docs/[A-Za-z0-9][A-Za-z0-9_.-]*\.md(?:#[\w.-]+)?\Z")
LINK = re.compile(r"\[([^\]\n]+)\]\((docs/[^\s)]+\.md(?:#[^\s)]*)?|#[\w.-]+)\)")
LABEL = re.compile(r"[\w][\w .,()–’'/-]{0,75}\Z")


def plain_label(cell):
    return LINK.sub(r"\1", cell)


def table_rows(text):
    from scripts import public_release_result_index as index
    if text.splitlines()[4:5] == [index.HEADER]:
        return index.table(text)
    rows, errors = section_four_result_table(text)
    if errors:
        raise ValueError("; ".join(errors))
    if len({r.sha256 for r in rows}) != len(rows):
        raise ValueError("Duplicate result rows are not joinable")
    return rows


def load(path):
    if path.is_symlink() or not path.is_file() or path.parent.is_symlink():
        raise ValueError(f"Expected a regular row link file: {path}")
    return _object_from_bytes(path.read_bytes(), path)


def _bytes(source):
    if isinstance(source, bytes):
        return source
    if source.is_symlink() or source.parent.is_symlink() or not source.is_file():
        raise ValueError(f"Only regular files can be linked: {source}")
    return source.read_bytes()


def _paragraph_index(text, pin):
    """Pin the opening line as well as the full file. Never infer a result from prose."""
    if not isinstance(pin, str) or not re.fullmatch(r"[0-9a-f]{64}", pin):
        raise ValueError("Invalid paragraph digest")
    lines = text.splitlines()
    indices = [i for i, line in enumerate(lines) if hashlib.sha256(line.encode()).hexdigest() == pin]
    if len(indices) != 1:
        raise ValueError("Missing or ambiguous memo paragraph")
    i, = indices
    if not (lines[i].startswith("- ") or (re.match(r"^[\w*]", lines[i]) and (not i or not lines[i-1].strip()))):
        raise ValueError("A memo link must target the start of a paragraph or list item")
    return i


def destination(link):
    if "paragraph_sha256" not in link:
        return link["href"]
    return link["href"].split("#")[0] + "#memo-" + link["paragraph_sha256"]


def memo_markdown(name, text, record):
    """Add anchors to the rendered copy without changing the memo, its proof, or its receipts."""
    lines = text.splitlines(keepends=True)
    pins = {item["paragraph_sha256"] for row in record["rows"] for item in row["links"]
            if item["href"].split("#")[0] == name and "paragraph_sha256" in item}
    for pin in sorted(pins):
        i = _paragraph_index(text, pin)
        offset = 2 if lines[i].startswith("- ") else 0
        original = lines[i]
        lines[i] = original[:offset] + f'<span id="memo-{pin}"></span>' + original[offset:]
    return "".join(lines)


class AnchorIndex(HTMLParser):
    """Read the actual rendered heading ids and verify each paragraph in its own section."""

    def __init__(self, html):
        super().__init__()
        self.locations = defaultdict(list)
        self.headings = {}
        self.feed(html)
        self.close()

    def handle_starttag(self, tag, attrs):
        ident = dict(attrs).get("id")
        if tag in {"h1", "h2", "h3", "h4", "h5", "h6"}:
            level = int(tag[1])
            self.headings = {n: h for n, h in self.headings.items() if n < level}
            if ident:
                self.headings[level] = ident
        if ident:
            self.locations[ident].append(tuple(self.headings.values()))


def check_anchors(paper, record, rendered):
    """Reject missing, ambiguous and misdirected anchors, including unused fallbacks."""
    indexes = {}
    for row in record["rows"]:
        for item in row["links"]:
            name, _, anchor = item["href"].partition("#")
            if not anchor:
                continue
            if not name:
                name = REPORT
            if name not in indexes:
                indexes[name] = AnchorIndex(rendered(name)).locations
            anchors = indexes[name]
            if len(anchors[anchor]) != 1:
                raise ValueError(f"{paper}: missing or ambiguous section {item['href']}")
            if "paragraph_sha256" in item:
                target = destination(item).partition("#")[2]
                if len(anchors[target]) != 1 or anchor not in anchors[target][0]:
                    raise ValueError(f"{paper}: paragraph outside its named section {item['href']}")


TRAILING = re.compile(r"(?:\s+See (?:the )?)?(?:" + LINK.pattern + r")(?:[.,;] +" + LINK.pattern + r")*[.]?$")


def comparison_cell(cell):
    """Move trailing link-only notes, retaining linked phrases in running prose."""
    match = TRAILING.search(cell)
    if match and cell[:match.start()].rstrip().removesuffix("**").rstrip("”’\"'").endswith((".", "!", "?")):
        cell = cell[:match.start()].rstrip()
    return plain_label(cell)


def reader_comparison(cell, data):
    """Use the reviewed row for wording. Only a missing impact can be supplied.

    Older immutable comparison rows can predate impact recording. A separate
    category map can supply a grade, but cannot change the label, erase a
    recorded grade, or move an impact to a proof note.
    """
    from scripts.report_statement_labels import format_heading, parse_cell

    source = comparison_cell(cell)
    parsed = parse_cell(source)
    categories = data.get("categories")
    if not isinstance(categories, dict) or categories.keys() != set(parsed.labels):
        raise ValueError("Row categories disagree with the statement heading")
    grades = {key: value for key, value in categories.items() if value is not None}
    heading = format_heading(parsed.labels, grades)
    if any(grades.get(key) != grade for key, grade in parsed.grades.items()):
        raise ValueError("Cannot change or omit a recorded statement grade")
    text = heading + (" " + parsed.explanation if parsed.explanation else "")
    return text


def display_order(record, by_digest):
    """Apply an optional complete permutation after the audited rows are matched."""
    if "display_order" not in record:
        return list(by_digest)
    order = record["display_order"]
    if ("audit/checked_results.json" in record["source_files"]
            or not isinstance(order, list) or len(order) != len(by_digest)
            or not all(isinstance(key, str) for key in order)
            or set(order) != set(by_digest)):
        raise ValueError(f"{record['paper']}: display_order must list each Section 4 row digest once")
    return order


def validate(paper, text, record, documents):
    """Reject stale joins. A row may have zero, one or many selected destinations."""
    fields = {"schema", "paper", "rows", "documents", "report_sha256", "source_files"}
    checked = isinstance(record, dict) and record.get("schema") == 3
    if checked:
        from scripts import public_release_result_index as index
        from scripts.public_release_checked_report import ROW_FIELDS
        fields.add("scope_sha256")
        if (not isinstance(record.get("source_files"), dict)
                or set(record["source_files"]) != {index.INDEX}
                or text.splitlines()[4:5] == [index.HEADER]):
            raise ValueError(f"{paper}: expected a full report with only a checked result source")
    if (not isinstance(record, dict) or set(record) - {"display_order"} != fields
            or type(record["schema"]) is not int or not isinstance(record["source_files"], dict)
            or record["schema"] not in (2, 3) or record["paper"] != paper or not isinstance(record["rows"], list)):
        raise ValueError(f"{paper}: invalid result link record")
    if record["report_sha256"] != hashlib.sha256(text.encode()).hexdigest():
        raise ValueError(f"{paper}: report has changed since link review")
    source = {r.sha256: r for r in table_rows(text)}
    pins = record["documents"]
    if not isinstance(pins, dict):
        raise ValueError(f"{paper}: expected a document index")
    used = set()
    selected = {}
    for data in record["rows"]:
        optional = {"categories", "context", "source_item_ids", "source_presentation_id", "proof_item_ids", "supporting_item_ids"}
        if (not isinstance(data, dict)
                or (set(data) != ROW_FIELDS if checked else set(data) - optional != {"row_sha256", "result", "links"})
                or not isinstance(data["row_sha256"], str) or data["row_sha256"] not in source
                or data["row_sha256"] in selected or not isinstance(data["links"], list)):
            raise ValueError(f"{paper}: stale, duplicate or unknown row")
        row = source[data["row_sha256"]]
        if data["result"] != plain_label(row.result):
            raise ValueError(f"{paper}: result label mismatch")
        if not checked and "audit/checked_results.json" in record["source_files"] and (data["links"] or "context" in data):
            raise ValueError(f"{paper}: result indexes cannot include memo links or commentary")
        if not checked and "audit/checked_results.json" in record["source_files"]:
            if "categories" in data:
                raise ValueError(f"{paper}: index rows have no statement comparison")
        else:
            reader_comparison(row.comparison, data)
        note = data.get("context", "")
        if (not isinstance(note, str) or not note.isprintable() or "://" in note or note.strip() != note or len(note) > 330
                or any(char in note for char in "<>|[]*_`$\\&")):
            raise ValueError(f"{paper}: invalid plain text note")
        hrefs, labels, destinations = set(), set(), set()
        for link in data["links"]:
            if not isinstance(link, dict) or set(link) - {"paragraph_sha256"} != {"label", "href"}:
                raise ValueError(f"{paper}: expected a label and href")
            label, href = link["label"], link["href"]
            if (not isinstance(label, str) or not LABEL.fullmatch(label) or label != label.strip() or not label.isprintable()
                    or not isinstance(href, str)
                    or not (re.fullmatch(r"#[\w.-]+", href)
                            or (MEMO.fullmatch(href) and href.split("#")[0] in documents))):
                raise ValueError(f"{paper}: invalid or unpublished result link for {data['result']}")
            path, _, fragment = href.partition("#")
            if ("clarification" in path.lower() or "source clarification" in label.casefold()) and not fragment:
                raise ValueError(f"{paper}: source clarification requires a section anchor")
            if not path and "paragraph_sha256" in link:
                raise ValueError(f"{paper}: in-report links must use a named section")
            if path and path not in used:
                raw = _bytes(documents[path])
                if pins.get(path) != hashlib.sha256(raw).hexdigest():
                    raise ValueError(f"{paper}: review links to changed memo {path}")
                used.add(path)
            if "paragraph_sha256" in link:
                _paragraph_index(_bytes(documents[path]).decode(), link["paragraph_sha256"])
                if not fragment:
                    raise ValueError(f"{paper}: paragraph must be in a named section")
            # Links may share a heading when they lead to distinct paragraphs.
            if destination(link) in destinations or label.casefold() in labels:
                raise ValueError(f"{paper}: duplicate result link for {data['result']}")
            hrefs.add(href)
            destinations.add(destination(link))
            labels.add(label.casefold())
        old = {href for _, href in LINK.findall(row.result + " " + row.comparison)}
        if old - hrefs:
            raise ValueError(f"{paper}: missing row links {sorted(old - hrefs)}")
        selected[row.sha256] = data
    if list(selected) != list(source):
        raise ValueError(f"{paper}: each result row needs an explicit link list in report order")
    if set(pins) != used:
        raise ValueError(f"{paper}: inconsistent memo inventory")
    return {key: selected[key] for key in display_order(record, source)}


def reader_markdown(paper, text, record, documents):
    """Project a copy only; do not rewrite the Markdown bound to audit evidence."""
    from scripts.report_json_projection import with_summary_heading

    selected = validate(paper, text, record, documents)
    text = with_summary_heading(text)
    annotated = any(v["links"] or v.get("context") for v in selected.values())
    graded = any(any(grade is not None for grade in data.get("categories", {}).values())
                 for data in selected.values())
    if not annotated and not graded and "display_order" not in record:
        return text
    rows = table_rows(text)
    lines = text.splitlines(keepends=True)
    # Require an exact table match in Section 4. A second lookalike fails closed.
    expected = [(r.result, r.comparison) for r in rows]
    starts = [i for i, line in enumerate(lines) if re.match(r"^ {0,3}##\s+4\.\s+", line)]
    if len(starts) != 1:
        raise ValueError(f"{paper}: ambiguous Section 4")
    start = starts[0] + 1
    end = next((i for i in range(start, len(lines)) if re.match(r"^ {0,3}##\s+", lines[i])), len(lines))
    matches = [i for i in range(start + 2, end) if _table_cells(lines[i]) == expected[0]
               and [_table_cells(v) for v in lines[i:i+len(rows)]] == expected]
    if len(matches) != 1:
        raise ValueError(f"{paper}: could not locate audited result rows")
    first, = matches
    header = _table_cells(lines[first-2])
    if not header or len(header) != 2:
        raise ValueError(f"{paper}: invalid result header")
    if not annotated and not graded:
        # Preserve the original spelling, spacing and line endings of a plain table.
        cells = {row.sha256: lines[i].rstrip("\r\n") for i, row in enumerate(rows, first)}
        for i, key in enumerate(selected, first):
            ending = lines[i][len(lines[i].rstrip("\r\n")):]
            lines[i] = cells[key] + ending
        return "".join(lines)
    show_links = any(v["links"] for v in selected.values())
    table = ([f"| {header[0]} | {header[1]} | More information |\n", "| --- | --- | --- |\n"]
             if show_links else lines[first-2:first])
    by_digest = {row.sha256: row for row in rows}
    for key, data in selected.items():
        row = by_digest[key]
        links = "<br>".join(f"[{item['label']}]({destination(item)})" for item in data["links"])
        context = data.get("context", "")
        if context:
            context = " " + context
        extra = f' <span class="result-memos">{links}</span> |' if show_links else ""
        table.append(f"| {plain_label(row.result)} | {reader_comparison(row.comparison, data)}{context} |{extra}\n")
    return "".join(lines[:first-2] + table + lines[first+len(rows):])


def regular(root: Path, name: str) -> bytes:
    path = root / name
    if Path(name).is_absolute() or ".." in Path(name).parts:
        raise ValueError(f"Invalid path {name}")
    if path.resolve() != root.resolve() / name or path.is_symlink() or not path.is_file():
        raise ValueError(f"Expected a regular tracked file under the selected root: {name}")
    return path.read_bytes()


def project(artifacts, tracked, read, *, required=False):
    """Materialize exactly the tracked public reports, never hidden paper files.

    Only the site/release selector may choose the artifact set. When the
    collection is present, every selected report needs a record, even if all
    link lists are empty. Retain support for sites that predate this format.
    """
    files = {f for f in tracked if f.startswith(DIRECTORY.as_posix() + "/")}
    if not files and not required:
        return {}, {}
    reports = {p.parts[1]: f for f in artifacts if (p := PurePosixPath(f)).parts[:1] == ("papers",)
               and len(p.parts) == 3 and p.name == REPORT}
    expected = {(DIRECTORY / (k + ".json")).as_posix() for k in reports}
    if files != expected or (required and not reports):
        raise ValueError(f"Missing or extra public report link records: {sorted(files ^ expected)}")
    from scripts.public_release_report_rows import validate_source_files
    from scripts.report_statement_labels import validate_report

    records = {}
    projections = {}
    for paper, name in sorted(reports.items()):
        if not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_-]*", paper):
            raise ValueError(f"Invalid paper identifier {paper}")
        path = DIRECTORY / (paper + ".json")
        record = _object_from_bytes(read(path.as_posix()), path)
        prefix = f"papers/{paper}/"
        documents = {f[len(prefix):]: read(f) for f in sorted(artifacts)
                     if f.startswith(prefix) and MEMO.fullmatch(f[len(prefix):])}
        text = read(name).decode()
        projections[paper] = reader_markdown(paper, text, record, documents)
        validate_source_files(record, text, tracked, read)
        validate_report(paper, projections[paper], record)
        records[paper] = record
    return records, projections
