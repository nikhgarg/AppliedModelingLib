#!/usr/bin/env python3
"""Render pending portable comparisons without adopting their judgments."""
from __future__ import annotations

import argparse
from collections import Counter
import sys
from pathlib import Path

START = '<!-- BEGIN GENERATED COMPARISONS -->'
END = '<!-- END GENERATED COMPARISONS -->'
LABELS = {
    'exact': 'Exact',
    'formalization_gap': 'Formalization gap',
    'typos': 'Typo',
    'source_clarification': 'Source clarification',
    'additional_assumptions': 'Additional assumptions',
    'corrected_result': 'Corrected result',
    'incorrect': 'Incorrect',
    'unresolved': 'Unresolved',
}


def read(path: Path):
    from scripts.validate_portable_classification import parse_json
    return parse_json(path.read_bytes())


def cell(value: str) -> str:
    return str(value).replace('|', r'\|').replace('\n', ' ')


def render(folder: Path, validate=None, *, concise: bool = False) -> str:
    if validate is None:
        from scripts.validate_portable_classification import validate
    audit = folder / 'audit'
    source_map_path = audit / 'paper_statement_map.json'
    source_map_raw = source_map_path.read_bytes()
    from scripts.validate_portable_classification import parse_json
    mapping = parse_json(source_map_raw)
    comparisons = read(audit / 'comparison_facts_pending.json')
    bindings = read(audit / 'target_bindings.json')
    intake_path = audit / 'result_classification_intake.json'
    intake = read(intake_path) if intake_path.is_file() else None
    findings_by_id = {finding['id']: finding for finding in intake['findings']} if intake else {}
    problems = (validate(source_map_raw, bindings, comparisons, intake) if intake is not None
                else validate(source_map_raw, bindings, comparisons))
    if problems:
        raise ValueError('; '.join(problems))
    targets = {binding['target_id']: binding['lean_declaration'] for binding in bindings}
    duplicate_names = {name for name, count in Counter(targets.values()).items() if count > 1}
    bound_by_claim = {}
    for binding in bindings:
        for atom_id in binding['source_claim_atom_ids']:
            bound_by_claim.setdefault((binding['source_item_id'], atom_id), set()).add(binding['target_id'])
    grouped = {}
    for comparison in comparisons:
        if comparison['observation_role'] != 'current':
            continue
        grouped.setdefault(comparison['source_item_id'], []).append(comparison)
    lines = ['| Source claim | Proposed comparison | Lean target |', '| --- | --- | --- |']
    for item_id, item in mapping['items'].items():
        atom_names = {a['id']: a.get('semantic_claim') or
                      f"{item.get('statement', 'Source claim')} [clause {a['id']}]"
                      for a in item.get('source_claim_atoms', [])}
        if not atom_names:
            claim = item.get('printed_label') or item.get('statement') or item_id
            lines.append(f'| {cell(claim)} | **Not assessed.** No claim clauses are recorded. | — |')
        for comparison in grouped.get(item_id, []):
            clauses = comparison['source_claim_atom_ids']
            claim = ' '.join(atom_names[a] for a in clauses)
            if item.get('printed_label'):
                claim = f"{item['printed_label']}: {claim}"
            facts = comparison['facts']
            candidate = comparison.get('candidate_source_error')
            proposed = comparison.get('proposed_classification')
            if candidate:
                label = LABELS.get(proposed, 'Possible source error')
                gap_grade = comparison.get('gap_impact', {}).get('grade')
                if proposed == 'formalization_gap' and gap_grade:
                    label = gap_grade.replace('_', ' ').capitalize() + ' formalization gap'
                impact = comparison.get('classification_impact', {}).get('grade')
                source_impact = findings_by_id[candidate['finding_id']].get('source_impact', {}).get('grade')
                comparison_evidence = [p for p in facts['premise_findings'] if p['provenance'] not in {
                    'derived', 'stated_in_result', 'stated_elsewhere_in_source'}] + [
                    d for d in facts['material_differences'] if d['scope'] == 'statement']
                certainties = {x.get('qualification_evidence', {}).get('certainty', 'unassessed')
                               for x in comparison_evidence} or {'unassessed'}
                if proposed == 'unresolved' or (
                    proposed in {'typos', 'corrected_result', 'incorrect'} and impact != source_impact
                ):
                    comparison_grade = impact.replace('_', ' ') if impact else 'unassessed'
                    source_grade = source_impact.replace('_', ' ') if source_impact else 'unassessed'
                    label += ' (comparison impact ' + comparison_grade
                    for certainty in ('suspected', 'unassessed'):
                        if proposed != 'unresolved' and certainty in certainties:
                            label += '; comparison certainty ' + certainty
                    label += '); possible source error (source impact ' + source_grade + '; suspected)'
                elif proposed in {'typos', 'corrected_result', 'incorrect'} and certainties != {'suspected'}:
                    grade = impact.replace('_', ' ') if impact else 'impact unassessed'
                    comparison_certainty = ', '.join(c for c in ('confirmed', 'suspected', 'unassessed')
                                                     if c in certainties)
                    label += (' (' + grade + '; comparison certainty ' + comparison_certainty
                              + '; source error suspected)')
                else:
                    if proposed in {'formalization_gap', 'additional_assumptions', 'source_clarification', 'exact'}:
                        details = [impact.replace('_', ' ')] if impact else []
                        if proposed in {'additional_assumptions', 'source_clarification'}:
                            uncertain = [c for c in ('suspected', 'unassessed') if c in certainties]
                            if uncertain:
                                text = uncertain[0] if len(uncertain) == 1 else 'mixed: ' + ' and '.join(uncertain)
                                details.append('comparison certainty ' + text)
                        if details:
                            label += ' (' + '; '.join(details) + ')'
                        label += '; possible source error'
                        impact = source_impact
                    qualifier = impact.replace('_', ' ') + '; ' if impact else ''
                    label += ' (' + qualifier + 'suspected)'
            elif proposed in LABELS:
                label = LABELS[proposed]
                impact = comparison.get('gap_impact' if proposed == 'formalization_gap'
                                        else 'classification_impact', {}).get('grade')
                if proposed == 'formalization_gap' and impact:
                    label = impact.replace('_', ' ').capitalize() + ' formalization gap'
                observations = [p for p in facts['premise_findings'] if p['provenance'] not in {
                    'derived', 'stated_in_result', 'stated_elsewhere_in_source'}] + [
                    d for d in facts['material_differences'] if d['scope'] == 'statement']
                qualifiers = ([impact.replace('_', ' ')] if impact and proposed != 'formalization_gap' else [])
                if proposed not in {'exact', 'formalization_gap'} and any(
                        x.get('qualification_evidence', {}).get('certainty') == 'suspected' for x in observations):
                    qualifiers.append('suspected')
                if proposed in {'typos', 'corrected_result', 'source_clarification', 'additional_assumptions', 'incorrect'} and any(
                        x.get('qualification_evidence', {}).get('certainty', 'unassessed') == 'unassessed'
                        for x in observations):
                    qualifiers.append('certainty unassessed')
                if qualifiers:
                    label += ' (' + '; '.join(qualifiers) + ')'
            else:
                label = 'Pending'
            if proposed == 'exact':
                observations = [p for p in facts['premise_findings'] if p['provenance'] not in {
                    'derived', 'stated_in_result', 'stated_elsewhere_in_source'}] + [
                    d for d in facts['material_differences'] if d['scope'] == 'statement']
                uncertain = [x for x in observations if x.get('qualification_evidence', {}).get('certainty')
                             in {'suspected', 'unassessed'}]
                if uncertain:
                    reading = all(x.get('qualification_evidence', {}).get('evidence_level') ==
                                  'source_context_interpretation' or
                                  (x.get('qualification_evidence', {}).get('evidence_level') is None and
                                   x.get('provenance') in {'supported_interpretation', 'equivalent_convention'})
                                  for x in uncertain)
                    qualifier = 'source reading uncertain' if reading else 'comparison uncertain'
                    label = label.replace('Exact', 'Exact (' + qualifier + ')', 1)
            if proposed == 'exact' and facts['relationship'] == 'strengthening':
                label = label.replace('Exact', 'Exact (Lean implies source)', 1)
            explanation = comparison.get('provenance', {}).get('rationale', '')
            if facts['material_differences']:
                parts = []
                for difference in facts['material_differences']:
                    if difference['scope'] == 'proof':
                        change = difference.get('proof_change', {})
                        subject = {'source_proof': 'Source proof', 'lean_proof': 'Lean proof'}.get(
                            change.get('subject'), 'Proof')
                        kind = change.get('kind', 'unknown')
                        details = [kind.replace('_', ' ')] if kind != 'unknown' else []
                        certainty = difference.get('qualification_evidence', {}).get('certainty')
                        if certainty in {'suspected', 'unassessed'}:
                            details.append(certainty)
                        if details:
                            subject += ' (' + '; '.join(details) + ')'
                        parts.append(subject + ' comparison — source: ' + difference['source']
                                     + ' Lean: ' + difference['formalized'])
                    elif concise and not parts:
                        parts.append(difference['formalized'])
                    else:
                        parts.append('Source: ' + difference['source'] + ' Lean: ' + difference['formalized'])
                explanation = ' '.join(parts + ([explanation] if explanation and not concise else []))
            if facts['unresolved_obligations'] and (not concise or not explanation):
                unresolved = ' '.join(item if item.endswith(('.', '?', '!')) else item + '.'
                                      for item in facts['unresolved_obligations'])
                explanation = (explanation + ' ' if explanation else '') + 'Unresolved: ' + unresolved
            if proposed == 'formalization_gap' and any(
                    x.get('qualification_evidence', {}).get('certainty') in {'suspected', 'unassessed'}
                    for x in facts['premise_findings'] + [d for d in facts['material_differences']
                                                          if d['scope'] == 'statement']
                    if x.get('provenance') not in {'supported_interpretation', 'derived',
                                                   'stated_in_result', 'stated_elsewhere_in_source'}):
                explanation = (explanation + ' ' if explanation else '') + 'Some comparison evidence remains uncertain.'
            qualifications = [p for p in facts['premise_findings']
                              if p['provenance'] in {'additional', 'unresolved_source_implication',
                                                     'conclusion_equivalent', 'supported_interpretation'}]
            if qualifications:
                conditions = []
                for p in qualifications:
                    condition = p['condition'].rstrip('.')
                    evidence = p.get('qualification_evidence', {})
                    if (proposed in {'exact', 'formalization_gap'} and
                            p['provenance'] == 'supported_interpretation' and
                            evidence.get('certainty') in {'suspected', 'unassessed'}):
                        reason = ('source reading uncertain' if evidence.get('evidence_level') in
                                  {None, 'source_context_interpretation'} else 'comparison evidence uncertain')
                        condition += ' (' + reason + ')'
                    conditions.append(condition)
                condition_label = 'Condition: ' if len(conditions) == 1 else 'Conditions: '
                explanation = (explanation + ' ' if explanation else '') + condition_label + '; '.join(conditions) + '.'
            if candidate and candidate.get('evidence_summary'):
                explanation = (explanation + ' ' if explanation else '') + candidate['evidence_summary']
            impact_assessments = [('Formalization-gap', comparison.get('gap_impact')),
                                  ('Comparison', comparison.get('classification_impact'))]
            if candidate:
                impact_assessments.append(('Source', findings_by_id[candidate['finding_id']].get('source_impact')))
            for subject, assessment in impact_assessments:
                if assessment and assessment.get('grade_confidence') == 'tentative':
                    explanation = (explanation + ' ' if explanation else '') + subject + ' impact grade is tentative.'
            target = targets[comparison['target_id']]
            target_display = f'`{cell(target)}`'
            if target in duplicate_names:
                target_display += f" (target `{cell(comparison['target_id'])}`)"
            lines.append(f'| {cell(claim)} | **{label}.** {cell(explanation)} | {target_display} |')
        compared = {(atom, row['target_id']) for row in grouped.get(item_id, [])
                    for atom in row['source_claim_atom_ids']}
        for atom_id, name in atom_names.items():
            bound = bound_by_claim.get((item_id, atom_id), ())
            claim = f"{item['printed_label']}: {name}" if item.get('printed_label') else name
            if not bound:
                lines.append(f'| {cell(claim)} | **Not assessed.** No target is bound in this package. | — |')
            for target_id in sorted(bound):
                if (atom_id, target_id) not in compared:
                    lines.append(f'| {cell(claim)} | **Not assessed.** No comparison is recorded for this target. | '
                                 f'`{cell(targets[target_id])}` (target `{cell(target_id)}`) |')
    return '\n'.join(lines)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('papers', type=Path, nargs='+', help='portable paper directories')
    parser.add_argument('--update-report', action='store_true',
                        help='Replace the marked comparison table in each existing report')
    parser.add_argument('--concise', action='store_true',
                        help='Summarize details; use the JSON records for the complete comparison')
    args = parser.parse_args()
    if __package__ in (None, ''):
        sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
    from scripts.validate_portable_classification import validate
    for folder in args.papers:
        table = render(folder, validate, concise=args.concise)
        if not args.update_report:
            print(table)
            continue
        path = folder / 'FINAL_VALIDATION_REPORT.md'
        report = path.read_text(encoding='utf-8')
        if report.count(START) != 1 or report.count(END) != 1 or report.index(START) >= report.index(END):
            raise ValueError(f'{path}: expected exactly one ordered pair of table markers')
        before, rest = report.split(START, 1)
        _, after = rest.split(END, 1)
        path.write_text(before + START + '\n\n' + table + '\n\n' + END + after, encoding='utf-8')


if __name__ == '__main__':
    main()
