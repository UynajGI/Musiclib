# 旋律与曲式的资料和判定范围

下列谱例均为自拟。时值沿用 `Core.Duration`，以四分音符为 1。音高同时保留字母和半音位置。

## 旋律

- Open Music Theory 的 [Introduction to Species Counterpoint](https://viva.pressbooks.pub/openmusictheory/chapter/species-counterpoint/) 在 “Composing a Cantus Firmus” 中提出单一高点和四度及以上跳进后的反向级进。`singleClimax` 的实现位于 `Musiclib.Syntax.Phrase` 命名空间，按发音顺序从 0 计数，要求唯一最高音位于内部。`highPoints` 保留全部并列位置。轮廓与高点忽略休止。`compensated` 限于正时值、无休止的定旋律，末尾未补偿的大跳也不通过。大跳须同时跨至少三个字母步及同向至少三个半音，补偿为反向大小二度。
- [Harmonic Elision](https://viva.pressbooks.pub/openmusictheory/chapter/harmonic-elision/) 和 [Reinterpreting Augmented Sixth Chords](https://viva.pressbooks.pub/openmusictheory/chapter/reinterpreting-augmented-sixth-chords/) 讨论导音上行、属七和弦七音下行及其例外。`tendency` 和 `resolves` 在已知大调属七和声的前提下检查 7–1 和 4–3 的常规小二度解决。`tensionCurve` 是本库的简化指标。当前音属于上述倾向音和大跳到达音各计 1，范围为 0 至 2。指标不推断和声或听众的主观张力。
