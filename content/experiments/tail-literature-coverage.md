## 问题

已发表的最优界定理（Xi、Shi–Yang、Li–Shi、Zhou）在各自的图类上是否已经推出 sandwich 性质？它们能覆盖多少开放的尾部义务（[[tail-obligations]]）和多少已扫描的秩 4 类？

## 方法

1. 重读四篇论文：Xi 2012 §1.4(a)、Zhou 2013 §1.2 明确 \(a\le c\) 等价于 \(\deg f\le c\)（[[a-function-vs-degree]]），四篇证明的都是 \(\deg f_{x,y,z}\le N(W)\)，经 \(T_{w_I}^2\) 论证直接推出 maximal-spherical sandwich。Xi Lemma 2.2、Li–Shi Lemmas 2.7–2.9、Zhou Lemma 3.1–3.4（概念站审校后细化为 Lemma 3.1、Corollaries 3.2–3.3、Lemma 3.4）是只依赖局部三、四元组标号的 [[forbidden-prefix-lemmas]]，对任意 Coxeter 群成立。
2. 脚本把每个开放行、incidence 与模板按图类分桶：无 2 边（[[xi-2012-complete-graph]] / [[shi-yang-2016-weighted-complete]]）、无 3 边（[[li-shi-2019-no-three]]）、两者兼有、混合（同时有 2 边与 3 边，无已发表定理适用）。
3. 对混合行，按目标二面体 core \(\{a,b\}\) 与外点 \(r\) 的标号统计首步挂接模式：只有 \((m_{ra},m_{rb})\) 为 \((2,2)\) 或 \(\{2,3\}\) 时，首步（Li–Shi Lemma 2.10 中 \(p=1\)）抵消不被已发表的局部引理排除。
4. 用 Burnside 引理（[[burnside-lemma]]、[[rank4-class-counting]]）按 \(S_4\) 作用计数各层连通秩 4 类，并与扫描总数对照。

## 规模与参数

9,924 个开放行、16,428 个 incidence、12,155 个模板；扫描层 \(\le7\) 到 23，共 6,270,858 类。用户另提供的补充文献包中 5 份 PDF 与已有文件 SHA-256 逐一相同，未新增文献。2026-10-15。

## 结果

- 开放行：7,984 行（80.5%）落在无 2 边或无 3 边图类，剩 1,940 个混合行 / 1,862 个模板（按类型：D1 536、D2 347、D3 15、P1 严格 gap 1,002、P0 残余 40）。
- 混合行首步模式：1,356 行所有外点都被 Xi 2.2 / Li–Shi 2.7 阻断首步；584 行含 \(\{2,3\}\) 或 \((2,2)\) 挂接外点（与 Zhou 秩 3 情形 (a) 的局部构型相同）。
- incidence 中混合 2,687 个，模板中混合 2,205 个。
- Burnside 计数逐层复现了全部扫描总数；已扫描的 6,270,858 类中只有 295,307 类（4.7%）是混合图，不被文献覆盖。

## 结论与局限

- 这是覆盖统计与规划产物，不闭合任何 cone 语言引理（[[literature-coverage]]）。被覆盖的行仍缺项目内的 Lean 见证。
- 覆盖依赖已发表证明，属于引用而非复核。
- 首步模式只控制 \(p=1\) 的抵消；\(p\ge2\) 的链需要另外论证。
- 同日讨论中提出的“抛物遗传与极小反例”论证（[[parabolic-heredity]]）与这里的混合图结论相互呼应，但该论证未写入任何报告，因此不单列为实验条目。

## 复现

```bash
cd project
python3 scripts/analyze_tail_literature_coverage_all_outside_v2.py
```

## 出处

- 主项目 `reports/large-label-tail-literature-coverage-all-outside-v2.md`
- 主项目 `playground/large-label-tail-literature-coverage-all-outside-v2.json`
- 主项目 `scripts/analyze_tail_literature_coverage_all_outside_v2.py` 文件头
- 主项目 `progress.md` 2026-10-15 第二至四条
