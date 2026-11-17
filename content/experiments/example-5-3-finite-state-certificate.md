## 问题

[[example-5-3]] 中奇边迫使 \(L(s_2)=L(s_3)=L(s_4)=b\)，偶边允许 \(L(s_1)=a\)，\(a,b>0\)，且 \(N_L(W)=\max\{3a+3b,6b\}\)。是否对全部 \(x,y,z\in W\) 与全部正权都有 \(\deg f_{x,y,z}\le N_L(W)\)？

## 方法

把 [[deletion-expansion]] 中的 Hecke 分支写成有限积自动机：

- 状态 \((P,Q)\)：\(P\) 是 Brink–Howlett 自动机状态，识别已读入的 \(y\) 前缀并保证输入约化；\(Q\) 抽象当前分支。
- 读入 \(s\)：若是 \(Q\) 的 ascent，\(Q\) 确定前进；若是 descent，可“停留”（记一次 stay，权 \(L(s)\)）或移到任一满足 \(\mu(Q',s)=Q\) 的前驱。允许全部反向前驱是可靠的上近似：可能加入伪路径，但不漏真实路径。
- 两组整数 max-plus 势函数 \(h\)，逐边验证 \(h(u)\ge\mathrm{weight}(u\to v)+h(v)\)：一组计全部 stay，一组只计 \(s_1\)-stay。
- 独立 checker 不导入生成器，重新实现 \(\mathbb Q(\sqrt3)\) 运算并重建全部根、状态、转移、积图与不等式。

## 规模与参数

- 23 个 elementary roots，174 个状态，408 条转移（[[elementary-roots]]、[[cone-type-automaton]]）。
- 积自动机 \(174^2=30{,}276\) 个状态、112,744 条去重边。
- 增广可达性审计 64,259 个 \((P,Q,d)\) 状态，按 stay 数 \(d=0,\dots,6\) 分别为 30,276 / 19,361 / 8,830 / 3,512 / 1,500 / 645 / 135。
- 纯 Python 标准库；证书 JSON 约 64k 行。checker 本机运行约 0.2 秒。

## 结果

任意删除路径满足

\[
A+B\le6,\qquad A\le3,
\]

其中 \(A\) 为 \(s_1\)-stay 数、\(B\) 为其余 stay 数；第七次 stay 不可达。于是 \(a\ge b\) 时 \(Aa+Bb\le3(a-b)+6b=3a+3b\)，\(a\le b\) 时 \(Aa+Bb\le6b\)，即

\[
\deg_v f_{x,y,z}\le\max\{3a+3b,6b\}=N_L(W)
\]

对全部 \(x,y,z\) 成立；两个最大 core 的最长元平方分别达到 \(3a+3b\) 与 \(6b\)，界是精确的。这就是 [[example-5-3-certificate]]：Example 5.3 满足 [[lusztig-conjecture-13-4]]，不是反例。

## 结论与局限

- 计算机辅助证明。数学信任边界是 Brink–Howlett elementary-root 定理与上述 Hecke 路径模拟的正确性；有限数据与图不等式由独立 checker 复算。
- 只解决这一个 Coxeter 系统，不推出一般猜想。
- 100 状态最小 cone DFA 不能替代 174 状态自动机：语言等价不保留删除历史，会产生伪七次 stay（见 [[hecke-deletion-shortcuts-refuted]]）。
- 证书已在 2026-09-04（研究环境）、2026-09-05（另一研究环境）复核，2026-10-15 再次只读运行 checker 与哈希校验，结果一致。

## 复现

```bash
cd research
(cd certificates && sha256sum -c SHA256SUMS)
python3 sagecode/check_finite_state_certificate.py       # 独立 checker
python3 sagecode/finite_state_bound_certificate.py       # 重新生成证书
```

## 出处

- 研究仓库 `reports/example-5.3-finite-state-proof.md`（Q9）
- 研究仓库 `research/sandwich/two-sided-exploration.md` §4–§5
- 研究仓库 `certificates/README.md`、`certificates/example-5.3-finite-state.json`（`augmented_audit` 字段）、`certificates/SHA256SUMS`
- 研究仓库 `sagecode/finite_state_bound_certificate.py`、`sagecode/check_finite_state_certificate.py`（提交 `f71e720`，2026-09-01）
- 主项目 `progress.md` 2026-09-01、2026-09-04
