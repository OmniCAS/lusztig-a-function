## 问题

在系统地扫描完整 8 边层之前，先在 历史计算节点上试了一个小切片：标号 \(\{2,3,4,8,\infty\}\) 且含 8 边的连通秩 4 类中是否有 sandwich 反例？

## 方法

与 [[rank4-gate-scan-through-label-7]] 相同的 cone-gate 判定。

## 规模与参数

605 个矩阵类。运行日期未记录，只知道早于 2026-09-06。

## 结果

605/605 判定，0 反例。

## 结论与局限

- 被完整 8 边层（6,622 类，见 [[rank4-frontier-labels-8-15]]）取代，后者包含该切片。
- 本机（研究环境）上没有找到这次运行的输出文件，数字只来自主项目的转述，无法独立复核。归入 [[rank4-frontier]] 的前史。

## 复现

无本机产物。完整 8 边层的复现方式见 [[rank4-frontier-labels-8-15]]。

## 出处

- 主项目 `progress.md` 2026-09-06 第二条（“历史计算节点曾完成小切片 labels={2,3,4,8,∞} 且含 8 边，605/605 decided”）
- 主项目 `reports/rank4-finite-label-frontier-through-16.md`“Executive summary”
