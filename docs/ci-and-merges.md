# Math0 CI and merges

Run checks for the files and dependencies a pull request actually changes. An
unrelated cluster of queued checks is not evidence for or against a result.

| Change | Verification to cite in review |
| --- | --- |
| Pages, site data or site generator | Pages build and site tests; no full Lean rebuild for site-only edits. |
| A standalone study | Its package build, certificate replay and audit. State what those cover and what is still a prose argument. |
| Integrated Lean library, catalog or audit plumbing | Full Lean rebuild, frozen-statement check and axiom audit. |
| Several of the above | The checks for each affected area. |

If work was checked internally, include the exact PR head and, where relevant,
the tested base, toolchain and lockfile, commands, outcome and links to logs.
Name what did not get checked. Ask an independent reviewer to say explicitly
whether they accept that receipt or require a named GitHub check. A receipt
does not replace a check GitHub requires or one a reviewer made a condition
of approval. Reconfirm on a new head; don't carry approval across changes.

Keep path filters in sync when adding or moving inputs. S87 and S94 include
their own files and all paths in their pin lists, including pins not presently
vendored. Their scheduled and manual replays remain available. The full clean
Lean build also runs weekly and on demand. CodeQL is unchanged.
