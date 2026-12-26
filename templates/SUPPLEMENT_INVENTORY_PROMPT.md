# Independent retained supplement inventory review

Review the candidate universe and its source/claim links in the managed bundle.
This is a scoped reporting inventory, not a search for every possible result in
the Lean repository or a new statement-semantic/proof audit.
The supplied `proposed_candidate_dispositions` are the inventory proposal to
check, not a prior review verdict. Check that every retained candidate has a
supported disposition; preserve omissions as omissions.

Check every retained candidate against its typed native proof reference. Source
routes identify selected endpoints. Every extra candidate must either be linked
to an included supplement that uses it, or explicitly excluded with an
evidence-based reason. Check that all supplied substantive extension,
conjecture and proof-annotation records have valid parent scopes and visible
report/memo homes, and that the supplied report sections and memos contain no
unrecorded substantive item within this retained reporting scope. Names alone
do not establish a relationship. Preserve multiple endpoints and parent results.

Fresh packets use `report_homes_format: owner-references-v1`; every supplied home
includes the exact report owner's `references`, including an empty list when
there are none. Read these roles alongside the prose and linked memo. A
`scope_boundary` recording an excluded extension, a `model_note` recording a
convention, or descriptive reuse commentary does not by itself assert another
theorem, conjecture or proof deviation. Do not demand duplicate owners for that
same fact. Conversely, a genuine asserted extension or proof deviation still
needs its supplement or annotation, even when it has a report reference. Check
the content against the role rather than accepting the role blindly. Preserve
`reported_only` and `not_issued` limits: documentary references grant no
mathematical approval or proof credit. Historical packets may lack typed roles;
request exact missing owner context when that prevents a decision.

Report `parts` own generated content: the `result_table` uses the current native
components and report rows, and a direct supplement/annotation part owns its
declared `report_home`. Typed `references` are documentary links, not a second
exhaustive ownership ledger. They may be sparse or appear where a memo link is
visible in another section; they need not duplicate every generated row or note.
A `reported_result_classification` speaks only for its named report-preimage
span and does not own a current generated result row. Check the existing native
owners and visible content for missing facts or conflicting scope, rather than
requiring duplicate references or relocating valid documentary references.
The reader's separate requirement that a note's memo link be visible in its
declared report home still applies; inspect the actual text for that link.

Keep unproved conjectures unproved. Separate source-proof deviations from Lean
implementation notes and theorem extensions. An annotation does not receive
supplementary theorem proof credit. Earlier judgments, human approvals and
production releases are not supplied or implied.

Return the existing scalar `supplement_inventory` output: `decision` (`accepted`,
`rejected` or `uncertain`), `rationale` and `uncertainty`. Use exactly those three
top-level keys, with no surrounding wrapper. Accept only a complete and consistent
inventory within the stated retained universe. Identify omissions
or incorrect links in the rationale; name exact missing artifacts when needed.
Resolved uncertainty uses `state: resolved`, `kind: none`, empty arrays for
`candidate_outcomes` and `resolution_needed`, and an empty `reason`.
Unresolved uncertainty uses `state: unresolved`, `kind: missing_evidence`,
`borderline_policy` or `other`, an array of `candidate_outcomes`, a `reason`,
and an array of exact requests in `resolution_needed`. Do not add findings,
public wording, a whole-source coverage claim or production acceptance.
