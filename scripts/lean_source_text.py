"""Small shared text helpers for Lean source snippets."""

import re

_CHAR_LITERAL = re.compile(r"'(?:[^'\\\n]|\\(?:[\\\"'rnt]|x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}))'")


def mask_lean_comments_and_strings(source: str) -> str:
    """Mask comments and strings while preserving offsets and character literals.

    This is a text helper for scaffold checks, not a complete Lean parser.
    """

    out = list(source)
    cursor = 0
    block_depth = 0
    in_line_comment = False
    in_string = False
    escaped = False
    while cursor < len(source):
        if in_line_comment:
            if source[cursor] == "\n":
                in_line_comment = False
            else:
                out[cursor] = " "
            cursor += 1
            continue
        if block_depth:
            if source.startswith("/-", cursor):
                out[cursor] = out[cursor + 1] = " "
                block_depth += 1
                cursor += 2
                continue
            if source.startswith("-/", cursor):
                out[cursor] = out[cursor + 1] = " "
                block_depth -= 1
                cursor += 2
                continue
            if source[cursor] != "\n":
                out[cursor] = " "
            cursor += 1
            continue
        if in_string:
            if source[cursor] != "\n":
                out[cursor] = " "
            if escaped:
                escaped = False
            elif source[cursor] == "\\":
                escaped = True
            elif source[cursor] == '"':
                in_string = False
            cursor += 1
            continue
        if source.startswith("--", cursor):
            out[cursor] = out[cursor + 1] = " "
            in_line_comment = True
            cursor += 2
            continue
        if source.startswith("/-", cursor):
            out[cursor] = out[cursor + 1] = " "
            block_depth = 1
            cursor += 2
            continue
        if source[cursor] == "'":
            # A prime can be part of an identifier, including a quoted one.
            # Be conservative after non-ASCII characters: a false rejection is
            # preferable to hiding code after an identifier from either caller.
            previous = source[cursor - 1] if cursor else " "
            identifier_tail = (previous.isalnum() or previous in "_'!?»" or
                               (not previous.isascii() and not previous.isspace()))
            char_literal = None if identifier_tail else _CHAR_LITERAL.match(source, cursor)
            if char_literal:
                cursor = char_literal.end()
                continue
        if source[cursor] == '"':
            out[cursor] = " "
            in_string = True
        cursor += 1
    if block_depth or in_string:
        raise ValueError(
            "Lean source has an unterminated comment or string"
        )
    return "".join(out)
