## 问题

主文献 arXiv:2503.06432 在 2026-09-24 发布 v10（comments “Final version”）。相对于项目一直使用的 v9 改了什么？按 v9 编号写的报告是否仍然有效？

## 方法

- 经 `export.arxiv.org` 下载 v10 PDF 与源码（arxiv.org HTTPS 经代理返回 504），解包到研究仓库 `reference/source-v10/`。
- 逐条比对 §1–5 的编号条目与 label，比较正文差异与新增附录。
- 核对正式发表版的 Crossref 与 Springer 元数据。

## 规模与参数

§1–5 全部 40 个编号条目；主 `.tex` 从 101.6 KB 增至 120.8 KB（arXiv 包体积从 52 KB 降到 32 KB 只因去掉 `.sav` / `.bbl` / `.toc` 等辅助文件）。

## 结果

- 40 个编号条目（含 Theorem 1.3 / 1.4 / 1.5、Proposition 3.11、Example 5.3、Remark 5.4）编号与 label 不变；正文只有记号统一（\(-1<B<1\) 写成 \(|B|<1\)）、图标签修正、证明内变量改名与致谢更新。
- 新增附录 A：把 \(T_xT_y\) 的展开重述为 Bruhat 图递增路径，Lemma A.1（[[appendix-a-bruhat-paths]]）。
- 新增附录 B（主要由审稿人给出）：Theorem B.1，每项 \(f_zT_z\) 都有 2-spherical 根集 \(\mathcal Q_z\subseteq N(y)\cap N(z)\) 且 \(|\mathcal Q_z|=\deg f_z\)（[[appendix-b-theorem]]）；新增参考文献 Brink–Howlett 1993 与 Fu 2012。
- 正式版：*Inventiones mathematicae*，DOI `10.1007/s00222-026-01453-1`（2026-09-23 online first）。付费墙，本机未取得全文；摘要与 27 条参考文献与 v10 一致，据此把 v10 视为接收稿。

## 结论与局限

- 旧报告按 v9 引用的编号仍有效；[[chen-hu-main-theorem]] 的陈述不变。概念站统一按 v10 编号。
- 正式版与 v10 的排版级差异无法逐字核验。
- 研究仓库中的 v10 文件尚未提交 git（`git status` 显示为未跟踪）。

## 复现

无可执行内容。文件位于研究仓库 `reference/2503.06432v10.pdf`、`reference/source-v10/`，以及主项目 `reference/`。

## 出处

- 主项目 `progress.md` 2026-10-15 第五、六条
- 主项目 `memory.md`“Canonical locations”与“Evidence and wording”
- 研究仓库 `git status`（`reference/2503.06432v10*`、`reference/source-v10/` 未跟踪）
