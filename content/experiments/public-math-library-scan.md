## 问题

一个公开数学研究与形式化成果合集中（本页不公开仓库标识），是否已有与 Lusztig a-函数有界性、Conjecture 13.4 或 Chen–Hu 论文相关的结果？是否有可复用的形式化？

## 方法

浅克隆仓库，对全部手稿目录的 TeX、`CONTENTS.md` 与 Lean 库做大小写不敏感的关键词检索（lusztig、a-function、cell、unequal parameter、2503.06432、coxeter、Hecke 等），逐条人工判定命中是否相关。

## 规模与参数

749 个手稿目录、131,918 个文本文件；仓库 HEAD `1581d4cb`（2026-10-12），Apache-2.0。2026-10-15。

## 结果

- 没有任何关于 a-函数、有界性性质、Conjecture 13.4、胞腔、不等参数 Hecke 代数或 Chen–Hu 的内容；“a-function”“Chen…Hu”命中均为误报，“Hecke algebra”命中几乎都是数论意义的 Hecke 代数。
- 相邻主题：Family 168（等参数 [[kl-polynomials]] 的组合不变性，有 Lean）与 Family 254（Artin 群的 \(K(\pi,1)\) 与抛物子群交）。
- 可复用的是其 Lean 库（基于 Mathlib，Lean 4.34.1）：KL 目录 34 个文件、42,948 行、0 个 `sorry`，含 Tits 表示、正根、降长根判据、长度可加分解、单参数 [[hecke-algebra]]（\(H_s^2=1+aH_s\)）、bar 对合、Bruhat / Dyer 路径；另有 `IsSpherical` 与抛物最长元。
- GitHub issues / PR 因 API 403 未检索。

## 结论与局限

- 对研究问题本身是负面结果；对形式化是正面线索：若 [[lean-tail-skeleton]] 将来接入 Mathlib，可以复用这些 Coxeter / Hecke 基础设施。
- 该 Lean 库只有单参数 Hecke 代数，不等参数部分需要自行扩展。
- 报告另做了飞书版本并已发送给用户（文档链接见主项目 `progress.md`）。

## 复现

无项目脚本；检索记录已保存至主项目内部归档。检索使用临时克隆，未保留在工作区。本页不提供克隆目录或检索记录的公开下载。

## 出处

- 主项目的数学形式化库关联分析报告（2026-10-15，内部归档）
- 主项目的数学形式化库检索记录（2026-10-15，内部归档）
- 主项目 `progress.md` 2026-10-15 的关联调研及文档交付记录
