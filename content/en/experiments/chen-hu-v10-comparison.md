## Question

On 2026-09-24 the main reference arXiv:2503.06432 was released as v10 (comments “Final version”). What changed relative to the v9 that the project had been using? Are the reports written with the v9 numbering still valid?

## Method

- Download the v10 PDF and source via `export.arxiv.org` (HTTPS to arxiv.org returned 504 through the proxy), and unpack them into the research repository's `reference/source-v10/`.
- Compare the numbered items and labels of §1–5 one by one, and compare the differences in the text and the new appendices.
- Check the Crossref and Springer metadata of the published version.

## Scale and parameters

All 40 numbered items of §1–5; the main `.tex` grew from 101.6 KB to 120.8 KB (the arXiv package shrank from 52 KB to 32 KB only because auxiliary files such as `.sav` / `.bbl` / `.toc` were removed).

## Result

- The numbers and labels of the 40 numbered items (including Theorem 1.3 / 1.4 / 1.5, Proposition 3.11, Example 5.3, Remark 5.4) are unchanged; the text has only unified notation (\(-1<B<1\) written as \(|B|<1\)), corrected figure labels, renamed variables inside proofs and updated acknowledgements.
- New Appendix A: it restates the expansion of \(T_xT_y\) as increasing paths in the Bruhat graph, Lemma A.1 ([[appendix-a-bruhat-paths]]).
- New Appendix B (mainly due to a referee): Theorem B.1, every term \(f_zT_z\) has a 2-spherical set of roots \(\mathcal Q_z\subseteq N(y)\cap N(z)\) with \(|\mathcal Q_z|=\deg f_z\) ([[appendix-b-theorem]]); new references Brink–Howlett 1993 and Fu 2012.
- Published version: *Inventiones mathematicae*, DOI `10.1007/s00222-026-01453-1` (online first 2026-09-23). It is behind a paywall and the full text was not obtained locally; the abstract and the 27 references agree with v10, and on this basis v10 is regarded as the accepted manuscript.

## Conclusions and limitations

- The numbers cited from v9 in the old reports remain valid; the statement of [[chen-hu-main-theorem]] is unchanged. The concept site uses the v10 numbering throughout.
- Typesetting-level differences between the published version and v10 cannot be checked word by word.
- The v10 files in the research repository have not yet been committed to git (`git status` shows them as untracked).

## Reproduction

Nothing executable. The files are in the research repository, `reference/2503.06432v10.pdf` and `reference/source-v10/`, and in the main project's `reference/`.

## Sources

- Main project `progress.md` 2026-10-15, entries five and six
- Main project `memory.md`, “Canonical locations” and “Evidence and wording”
- Research repository `git status` (`reference/2503.06432v10*`, `reference/source-v10/` untracked)
