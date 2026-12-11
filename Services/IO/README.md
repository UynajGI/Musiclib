# IO — 谱面编解码

目标（`PLAN.md` Stage 0/5）：`CertifiedScore → Score Data → {MusicXML, MIDI, LilyPond}`
的双向管线，既能导出发声，也能导入外部大师乐谱。

约定：

* 内部中介表示只有 `Core.Time` 的 `Score`，格式差异留在本目录；
* 解析失败必须是显式错误，不静默修补；
* 生成的谱面文件与中间产物放到 `_scratch/` 或 `reports/`，不进版本库。

当前只有本说明文件。
