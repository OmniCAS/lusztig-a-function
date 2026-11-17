## 问题

能否用 Brink–Howlett 的 [[elementary-roots]] 有限性，把 [[example-5-3]] 的 sandwich 问题变成有限自动机上的全长度计算？这是在研究仓库之外做的理论定向原型。

## 方法

- 在 \(\mathbb Q(\sqrt3)\) 中精确生成 elementary roots：从单根出发，仅当 \(-1<\langle\alpha,\alpha_s\rangle<0\) 时加入 \(s(\alpha)\)，无浮点判号。
- 以 elementary 反演集为状态构造识别约化字的 [[cone-type-automaton]]，并做 DFA 最小化（[[finite-automaton]]）。
- 对两个 core 检查语言包含 \(\operatorname{Red}(W^I)\operatorname{Red}(w_I)\operatorname{Red}({}^IW)\subseteq\operatorname{Red}(W)\)：反向语言乘积图上做可达性。
- 另写一个不导入 Sage、不导入生成器的标准库 checker，重建根闭包、DFA、最小化分块与可达闭包。

## 规模与参数

- 23 个 elementary roots，174 个 elementary-inversion 状态，408 条 ascent 转移，最小化为 100 个 cone 状态。
- 100 状态图上每个 core 检查 3,453 个 pair 状态 / 8,276 条边；反向子集确定化只需 126 / 127 个积状态。
- Sage 交叉校验：词长 0–12 的 3,350 个元素、13,400 个右邻接转移。

## 结果

- 两个 core 的反向语言乘积图都没有非约化 sink。
- 生成 1.3 MB 证书 `sandwich-certificate.json`，SHA-256 `c620ec24d904e6a627f14ca40158fecdd4c3eeb527051431ce7c7d45799a7a37`（本次只读复算一致），独立 checker 通过。
- 长度 8 内的 coset 候选计数复现有限盒搜索的 130 / 71。

## 结论与局限

原型当天即迁入研究仓库，分成两条正式证书：Hecke 删除界 [[example-5-3-finite-state-certificate]] 与语言包含 [[example-5-3-sandwich-automaton]]（本条目由后者取代）。原型文件保留在主项目 `playground/` 下，未进入版本库。

## 复现

```bash
cd project/playground/sandwich-theory
python3 check_sandwich_certificate.py                       # 标准库 checker
sage -python sandwich_automaton_prototype.py   # 重新生成（需 Sage）
```

## 出处

- 主项目 `progress.md` 2026-09-01（“在仓库外 `playground/sandwich-theory/` 完成理论定向原型”及随后两条）
- 主项目 `playground/sandwich-theory/sandwich_automaton_prototype.py`、`check_sandwich_certificate.py` 文件头说明
- 研究仓库 `research/sandwich/two-sided-exploration.md` §3、§8（闭包规则）
