# Publishing the AppliedModelingLib site

The public repository is [nikhgarg/AppliedModelingLib](https://github.com/nikhgarg/AppliedModelingLib).
GitHub Pages serves [the project site](https://gargnikhil.com/AppliedModelingLib/).
The Pages workflow deploys changes to `site/`, `papers/` or the workflow itself
on `main`. Reviewed formalization PDFs live in the paper folders. Keep source
papers out of the release unless redistribution has been approved.

## Repository links and redirects

Use the canonical repository and site URLs above for all new links. Keep the
former repository name free so GitHub can redirect older clones and links.
The personal website handles redirects for old Pages URLs, preserving queries,
fragments and deep links. Check both redirects with `site/check_deployed_site.py`.
The project uses the site's domain with the path `/AppliedModelingLib/`.
Keep assets relative and leave the project CNAME unset.

Existing fork owners can update their upstream remote.

```bash
git remote set-url upstream https://github.com/nikhgarg/AppliedModelingLib.git
git fetch upstream
```

For a direct clone, update `origin` instead. The remote name depends on the
clone; inspect `git remote -v` first. Fork contents still need normal syncing;
a rename does not automatically merge the new release into contributors' work.

References: [GitHub repository renames](https://docs.github.com/en/repositories/creating-and-managing-repositories/renaming-a-repository)
and [custom domains across project sites](https://docs.github.com/en/pages/configuring-a-custom-domain-for-your-github-pages-site/about-custom-domains-and-github-pages#using-a-custom-domain-across-multiple-repositories).

## Before Publishing

### Formalizations maintained in another repository

A link-only paper folder contains `external.json` and a generated `README.md`.
For example, `papers/PKG26AtomicFeaturesExternal` links to the standalone Atomic
Features formalization. Its manifest supplies the citation, the status reported
by that repository, and links to its report, Lean statements, theorem index, and
repository. It has no local proof target, `status.json`, or closeout credential.

Run `python3 scripts/public_release_external_references.py` after staging a new
manifest, and use `--check` to check the generated folder and table row. Ordinary
status regeneration preserves these rows in the same table. Record the external
revision and count physical lines in its tracked `.lean` files, excluding
dependencies. The website build and local preview add these snapshots to the
displayed paper and code totals; the underlying status index remains local.
Human-review counts are not inferred from an external report. The website build
validates the tracked references and renders their README pages. The release guard permits
only the two reference files in these folders, preventing private proof or source
files from being exported under the external-reference designation.

### Release checks

1. Decide whether the paper PDF should be linked externally or added as a final
   reviewed public artifact.
2. Review `site/index.html` for accurate contact text and non-generated prose.
3. Run `python3 scripts/sync_paper_status.py --check` to confirm
   `papers/status.json`, `papers/human_status.json`, `docs/PAPER_STATUS.md`,
   and the generated site status table are in sync. Use `papers/status.json`
   for detailed audit metadata.
4. Confirm the root `README.md` was not edited unless the user gave
   specific root-README instructions. Human README edits are allowed
   directly and do not require a lock-file refresh.
5. Run `python3 scripts/audit_repository.py` and confirm there are 0 errors.
6. Preview the static site locally, for example:

   ```bash
   python3 -m http.server 8765 --directory site
   ```

   Then check the home page.
7. Push the reviewed public release branch or merge it into public `main`
   through the [public release checklist](PUBLIC_RELEASE_CHECKLIST.md).
8. Confirm the Pages workflow deploys successfully.
9. Set the repository homepage URL to the Pages URL once the first deploy
   succeeds.

## Updating After Publication

Treat the site as a summary layer. The source of truth remains:

- paper-local `papers/<PaperName>/status.json` files for status and review
  metadata;
- generated `papers/human_status.json` for compact public status;
- generated `papers/status.json` for detailed aggregate status;
- generated status tables in `docs/PAPER_STATUS.md` and `site/index.html` for
  human summaries;
- paper-local `FINAL_VALIDATION_REPORT.md` files for detailed caveats; and
- `CONTRIBUTING.md` for the contribution policy.

When a paper status changes, update the paper-local `status.json`, run
`python3 scripts/sync_paper_status.py`, then update site prose only if
surrounding non-generated text needs to change. Do not update root README prose
unless the user gives specific root-README instructions.
