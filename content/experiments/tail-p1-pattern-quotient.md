## 问题

蓝图在全部 P1 连通行上可定义之后，能否按具体边标号做“保持目标不变”的重标号商，把 6,167 行压成少量证明入口？

## 方法

对每个连通行取保目标的规范原始边模式（目标边与非目标边的具体符号标号都保留），统计商模式数。

## 规模与参数

6,167 行 / 5,998 个模板；2026-09-07 05:35–05:37。

## 结果

只压到 6,103 个商模式（形状—模式对、族—模式对也都是 6,103），最常见的模式也只对应 2 行。原因是许多有界非目标标号互不相同。

## 结论与局限

- 这一商太细，不能作为证明入口，放弃；同日改用只保留目标相关信息与标号类别的粗接口商（329 类，见 [[tail-p1-structure-audits]]）。
- 产物通过了校验，作为负面结果保留。属于 [[tail-obligations]] 的 P1 过程记录。

## 复现

```bash
cd project
python3 scripts/build_tail_p1_connected_pattern_quotient_all_outside_v2.py
```

## 出处

- 主项目 `reports/large-label-tail-p1-connected-pattern-quotient-all-outside-v2.md`
- 主项目 `playground/large-label-tail-p1-connected-pattern-quotient-all-outside-v2.json`
- 主项目 `progress.md` 2026-09-06 节（“target-preserving canonical raw pattern quotient … 只压到 6,103 quotient patterns”）
