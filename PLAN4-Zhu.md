# 朱载堉应钟倍律的原数、位权与误差（39.2）

本附录保留第四版 39.2 对应钟倍律原数、位权与误差的原典对读。复算顺序为[位权与原数](Math/Global/ZhuMeasure.lean)，再到[音分换算](Math/Global/ZhuCents.lean)；各步保留原单位和取舍位数。不同卷次异文见[律书与谱本对照](PLAN4-Chapters39-44.md)，其他律表见[Math 来源](Math/Global/Sources.md)。

[第四版归档](PLAN4.md#领域目录与文献范围) · [第四版来源总表](PLAN4-Sources.md) · [全库来源与证据](THEORY.md#来源与证据)

以黄钟正律一尺为单位，《樂律全書》四库本转录给出的**应钟倍律**为 `1.059463094359295264561825` 尺。卷一〈不用三分損益第三〉的开立方结果、求次律的除数、〈積筭旁通圖〉的整数，与卷二十六《筭學新説》第七问答及两处积算表，六处逐位相合。全数有 **25 位有效数字，尺以下 24 位**。以下按 [39.2 分册](PLAN4-Chapters39-44.md) 所列原数、位权和十二步误差问题核对这一版本的正文。

| 复核步骤 | 依据 |
| --- | --- |
| 核对数字 | [卷一](#卷一的长度除数与积算)的长度与除数对照[卷二十六](#卷二十六的位权和开方)的位权 |
| 选择输入 | 分清[倍律、正律和半律](#倍律正律半律与表中精度)，保留短表的原精度 |
| 检查误差 | [数学复核](#数学复核)按转录长数推算，另查[页影目录与异文](#页影目录与待校文字) |

## 底本与年代

- 明朱载堉撰，[《樂律全書》卷一卷首](https://github.com/kanripo/KR1i0009/blob/ea4a170ba7f90fe0b78b638de65e1c3e0645dd66/KR1i0009_001.txt#L1-L17)题「欽定四庫全書」「律吕精義内篇一」。本文用 Kanripo 文渊阁本电子转录，`BASEEDITION` 与 `WITNESS` 均为 `WYG`。正文链接固定在提交 `ea4a170ba7f90fe0b78b638de65e1c3e0645dd66`。叶码依转录中的 `pb`，`a`、`b` 分别指叶前、叶后；链接行号是电子文件的行号。引文合并换行，保留数字、空位和异体字。
- [《樂律全書序》47a](https://github.com/kanripo/KR1i0009/blob/ea4a170ba7f90fe0b78b638de65e1c3e0645dd66/KR1i0009_000.txt#L936-L942)称「内篇主聲數者為本外篇主辨論者為末」；[49a](https://github.com/kanripo/KR1i0009/blob/ea4a170ba7f90fe0b78b638de65e1c3e0645dd66/KR1i0009_000.txt#L973-L981)列内篇篇目；[51a](https://github.com/kanripo/KR1i0009/blob/ea4a170ba7f90fe0b78b638de65e1c3e0645dd66/KR1i0009_000.txt#L1009-L1017)署「萬厯丙申正月朔日鄭世子臣載堉稽首頓首謹序」。1596 年为序文题年。卷前另收[乾隆五十一年十二月十七日上谕，1a 至 2b](https://github.com/kanripo/KR1i0009/blob/ea4a170ba7f90fe0b78b638de65e1c3e0645dd66/KR1i0009_000.txt#L8-L40)，令永瑢等分条订证。
- 卷号从卷首题名。[《筭學新説》卷首](https://github.com/kanripo/KR1i0009/blob/ea4a170ba7f90fe0b78b638de65e1c3e0645dd66/KR1i0009_027.txt#L1-L17)题「樂律全書卷二十六」，电子文件编号为 `027`。下文引用卷二十六解释卷一的计量和记数法。

## 卷一的长度、除数与积算

[内篇一第二条，4b 至 5a](https://github.com/kanripo/KR1i0009/blob/ea4a170ba7f90fe0b78b638de65e1c3e0645dd66/KR1i0009_001.txt#L83-L100)分列纵黍计律的九寸、每寸九分，以及横黍计度的十寸、每寸十分，称「名數雖異分劑實同」「起度之法十寸為尺」。[第三条，5b 至 6b](https://github.com/kanripo/KR1i0009/blob/ea4a170ba7f90fe0b78b638de65e1c3e0645dd66/KR1i0009_001.txt#L104-L129)取「黄鍾之長即度法一尺」。勾、股各十寸，合两平方积开平方，得蕤宾倍律；乘十寸再开平方，得南吕倍律；再乘两次十寸开立方，得应钟倍律。

| 卷一位置 | 转录原文 | 用途 |
| --- | --- | --- |
| [6b，127 至 129 行](https://github.com/kanripo/KR1i0009/blob/ea4a170ba7f90fe0b78b638de65e1c3e0645dd66/KR1i0009_001.txt#L127-L129) | 「開立方法除之得一尺○五分九釐四毫六絲三忽○九纎四三五九二九五二六四五六一八二五即應鍾倍律之率」 | 以尺起记的开方结果。 |
| [6b 至 7a，131 至 135 行](https://github.com/kanripo/KR1i0009/blob/ea4a170ba7f90fe0b78b638de65e1c3e0645dd66/KR1i0009_001.txt#L131-L135) | 「各律皆以黄鍾正數十寸乗之為實皆以應鍾倍數十寸○五分九釐四毫六絲三忽○九纎四三五九二九五二六四五六一八二五為法除之即得其次律也」 | 将一尺改写为十寸，作除数。 |
| [7a，139 行](https://github.com/kanripo/KR1i0009/blob/ea4a170ba7f90fe0b78b638de65e1c3e0645dd66/KR1i0009_001.txt#L139)；[10a，211 至 215 行](https://github.com/kanripo/KR1i0009/blob/ea4a170ba7f90fe0b78b638de65e1c3e0645dd66/KR1i0009_001.txt#L211-L215) | 「積筭旁通圖」「此條命尺為京」；「一○五九四六三○九四三五九二九五二六四五六一八二五」「右乃應鍾倍律積筭」 | 以一京表示一尺，逐位列整数 `D = 1059463094359295264561825`。 |

设 `q = 应钟倍律长 / 黄钟正律长`，则上引求次律的乘除法写成 `L_next = L / q`。[卷二十六 49b](https://github.com/kanripo/KR1i0009/blob/ea4a170ba7f90fe0b78b638de65e1c3e0645dd66/KR1i0009_027.txt#L1186-L1189)另述「凡長律生短律則以應鍾除之」「凡短律生長律則以大吕除之或以應鍾乗之」。若另设频率与有效长度成反比，向短律递推时才有 `f_next / f = q`。

## 卷二十六的位权和开方

[3a 至 3b〈大數〉](https://github.com/kanripo/KR1i0009/blob/ea4a170ba7f90fe0b78b638de65e1c3e0645dd66/KR1i0009_027.txt#L79-L92)明载「中等者萬萬為億萬萬億為兆萬萬兆為京」「今所用者特依筭書用中等之數耳」。依本书的中等数，亿为 `10^8`，兆为 `10^16`，京为 `10^24`。卷一「命尺為京」据此给出分母 `B = 10^24`。

[3b 至 4b〈小數〉〈平方積〉〈立方積〉](https://github.com/kanripo/KR1i0009/blob/ea4a170ba7f90fe0b78b638de65e1c3e0645dd66/KR1i0009_027.txt#L94-L118)列「幾尺　幾寸　幾分　幾釐　幾毫　幾絲　幾忽　幾微　幾纖」。长度相邻单位十进，平方积百进，立方积千进。[21a 至 21b](https://github.com/kanripo/KR1i0009/blob/ea4a170ba7f90fe0b78b638de65e1c3e0645dd66/KR1i0009_027.txt#L460-L473)又说明「纎已下位數不立名色」。开立方前的积数按三位一组读，开方所得的长度按下表逐位读。

| 尺 | 寸 | 分 | 釐 | 毫 | 絲 | 忽 | 微 | 纎 | 其后十六位 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 1 | 0 | 5 | 9 | 4 | 6 | 3 | 0 | 9 | `4359295264561825` |

[27a](https://github.com/kanripo/KR1i0009/blob/ea4a170ba7f90fe0b78b638de65e1c3e0645dd66/KR1i0009_027.txt#L594-L598)解释「從一至京亦是二十五位故以二十五位為極數耳」。[27b 第七问](https://github.com/kanripo/KR1i0009/blob/ea4a170ba7f90fe0b78b638de65e1c3e0645dd66/KR1i0009_027.txt#L601-L610)问南吕倍律以黄钟再乘后「開立方所得即應鍾倍律也其長幾何」，答「一尺○五分九釐四毫六絲三忽○九纎四三五九二九五二六四五六一八二五」。[28a 至 28b](https://github.com/kanripo/KR1i0009/blob/ea4a170ba7f90fe0b78b638de65e1c3e0645dd66/KR1i0009_027.txt#L617-L634)写「商第一位(得一尺)」「商第二位(得空寸)」「商第三位(得五分)」；[31a 至 31b](https://github.com/kanripo/KR1i0009/blob/ea4a170ba7f90fe0b78b638de65e1c3e0645dd66/KR1i0009_027.txt#L686-L699)写「商第八位(得空微)」「商第九位(得九纎)」。两个「○」各占一位，依次为空寸、空微。

[32a，第七问末](https://github.com/kanripo/KR1i0009/blob/ea4a170ba7f90fe0b78b638de65e1c3e0645dd66/KR1i0009_027.txt#L702-L712)列商至第九位后的余实，继称「如欲開至二十五位須用八十一位筭盤先將㽔賔南吕等律各開至於七十餘位然後乃得立方積實其商除法俱與前同」。此处给出继续求商的办法，第十至二十五位的逐步余实及末位取舍未逐项列出。

## 倍律、正律、半律与表中精度

[卷二十六 36a](https://github.com/kanripo/KR1i0009/blob/ea4a170ba7f90fe0b78b638de65e1c3e0645dd66/KR1i0009_027.txt#L801-L806)称「其倍正半三十六律二十五位開列于後」。下表将原数符逐位转为阿拉伯数字，以黄钟正律一尺为单位加小数点。卷三依据[26a〈新法倍正半律通長周徑羃積筭率立成〉](https://github.com/kanripo/KR1i0009/blob/ea4a170ba7f90fe0b78b638de65e1c3e0645dd66/KR1i0009_003.txt#L546-L548)及各列黄钟行定位。

| 应钟 | 卷二十六积算（两处互校） | 卷三通长 | 读数（卷二十六 / 卷三） |
| --- | --- | --- | --- |
| 倍律 | [38a 至 38b](https://github.com/kanripo/KR1i0009/blob/ea4a170ba7f90fe0b78b638de65e1c3e0645dd66/KR1i0009_027.txt#L864-L872)、[43b 至 44a](https://github.com/kanripo/KR1i0009/blob/ea4a170ba7f90fe0b78b638de65e1c3e0645dd66/KR1i0009_027.txt#L1022-L1026) | [27a](https://github.com/kanripo/KR1i0009/blob/ea4a170ba7f90fe0b78b638de65e1c3e0645dd66/KR1i0009_003.txt#L572-L574) | `1.059463094359295264561825` / `1.05946309435929526` |
| 正律 | [40b](https://github.com/kanripo/KR1i0009/blob/ea4a170ba7f90fe0b78b638de65e1c3e0645dd66/KR1i0009_027.txt#L928-L935)、[46a](https://github.com/kanripo/KR1i0009/blob/ea4a170ba7f90fe0b78b638de65e1c3e0645dd66/KR1i0009_027.txt#L1086-L1089) | [27b](https://github.com/kanripo/KR1i0009/blob/ea4a170ba7f90fe0b78b638de65e1c3e0645dd66/KR1i0009_003.txt#L597-L599) | `0.529731547179647632280912` / `0.52973154717964763` |
| 半律 | [42b](https://github.com/kanripo/KR1i0009/blob/ea4a170ba7f90fe0b78b638de65e1c3e0645dd66/KR1i0009_027.txt#L991-L994)、[48a](https://github.com/kanripo/KR1i0009/blob/ea4a170ba7f90fe0b78b638de65e1c3e0645dd66/KR1i0009_027.txt#L1149-L1152) | [28b](https://github.com/kanripo/KR1i0009/blob/ea4a170ba7f90fe0b78b638de65e1c3e0645dd66/KR1i0009_003.txt#L623) | `0.264865773589823816140456` / `0.26486577358982381` |

按倍、正、半依次取 `k = 1, 2, 4`。去掉小数点后，卷二十六各数为 `⌊D/k⌋`，卷三各数为 `⌊D/(k·10^7)⌋`。逐列整数核对相符。截位会留下末位差异，例如卷二十六正律积算乘二为 `D − 1`。

卷一[11a〈新造密率二種〉](https://github.com/kanripo/KR1i0009/blob/ea4a170ba7f90fe0b78b638de65e1c3e0645dd66/KR1i0009_001.txt#L229-L232)另取「倍律命寸為兆正律命寸為億」。[12a 至 12b](https://github.com/kanripo/KR1i0009/blob/ea4a170ba7f90fe0b78b638de65e1c3e0645dd66/KR1i0009_001.txt#L266-L270)及 [13a](https://github.com/kanripo/KR1i0009/blob/ea4a170ba7f90fe0b78b638de65e1c3e0645dd66/KR1i0009_001.txt#L293)的应钟两数换为尺，分别是 `105946309435929526 / 10^17` 和 `529731547 / 10^9`。卷二[4b 至 5a](https://github.com/kanripo/KR1i0009/blob/ea4a170ba7f90fe0b78b638de65e1c3e0645dd66/KR1i0009_002.txt#L88-L96)列三十六律；[7b 至 8a](https://github.com/kanripo/KR1i0009/blob/ea4a170ba7f90fe0b78b638de65e1c3e0645dd66/KR1i0009_002.txt#L152-L162)的应钟倍律通长只记至纎，合 `1.05946309` 尺，继而求得黄钟正律一尺。

## 数学复核

以黄钟正律一尺为单位，整数部分一位、小数部分二十四位，共二十五位有效数字。以下三个量分别表示原数、精确值和误差。换算频率比时须区分管长与其倒数。

| 量 | 定义与复核方式 |
| --- | --- |
| 表值 `q = D/B` | 将原数按位权写成整数 `D`，分母 `B = 10^24`。 |
| 精确比 `r` | 取正十二次方根 `r = 2^(1/12)`，比较 `D^12`、`2B^12` 与 `(D+1)^12`。 |
| 十二步误差 | 固定表值递推，计算 `2 − q^12`。每步另作舍入时须指定逐步取舍规则。 |

[Chinese.lean](Math/Global/Chinese.lean#L87-L91) 的 `Musiclib.Global.Chinese.zhu25` 取 `q = D/B`，`semitone` 取 `r = 2^(1/12)`。[Lu.lean](Math/Global/Lu.lean#L41-L55) 的 `successive_roots` 将两次开平方再开立方写成非负数满足 `x² = 2`、`y² = x`、`r³ = y`，与取正十二次方根等价。卷一的蕤宾、南吕、应钟倍律分别对应这三个根。

用整数幂直接比较，`D^12 < 2·10^288 < (D+1)^12`，故 `D = ⌊B·r⌋`，且 `0 < r − q < 10^(-24)`，对应 `zhu25_digits`、`zhu25_bound`。另有 `2·(2B)^12 < (2D+1)^12`，即 `r` 距 `q` 小于半个末位单位。此例按最接近值取舍与向下截位得到同一串数；这一数值关系和作者实际的舍入规则分开记录。

精确比满足 `r^12 = 2`。有限数的十二步误差满足 `6681/10^27 ≤ 2 − q^12 < 6682/10^27`，见 [root_octave、historical_gap](Math/Global/Lu.lean#L10-L32)。若用现代音分 `C(x) = 1200·log(x)/log(2)`，则对每个正整数 `n`，`0 < 100n − C(q^n) ≤ n·1200/(B·q·log(2))`，见 [semitone_cents、zhu25_cents](Math/Global/Lu.lean#L62-L90)。这些误差针对固定比值的幂。

[ZhuMeasure](Math/Global/ZhuMeasure.lean) 的 `weights`、`precision`、`exact_floor` 逐项核对两表六数。另设每一步除后均截到 `1/u` 尺。对正整数 `u`、任意初长 `x≥0` 和自然数 `n`，`geometric_loss` 给出逐步截位相对固定除数的损失上界，`divisor_error` 给出除数取近似值时的偏差。`total_error` 合并两个方向。`repeated_or_final` 从二尺开始，逐步截到寸得十八寸、十六寸，末步才截位则得十七寸。详见[逐律求长的误差](Blueprint/src/p4zhumeasure.tex)。

## 页影目录与待校文字

图像目录固定在 `64654536a200c1fc3591dbe280c23720d4c118ad`。下表简写文件名，例如卷一 `0029d` 对应 `WYG0213/WYG0213-0029d.png`。本次核到正文转录和页影目录，尚未逐叶核阅四库本图像或明代原刻。明刻本的刊刻年、叶码及与四库本之间的异文待实物或影印本校验。

| 目录 | 册号 | 叶码与图像后缀 |
| --- | --- | --- |
| [卷一](https://github.com/kanripo/KR1i0009/blob/64654536a200c1fc3591dbe280c23720d4c118ad/imglist/KR1i0009_001.txt#L8-L25) | `WYG0213` | 4b `0028d`；5b `0029b`；6a `0029c`；6b `0029d`；7a `0030a`；10a `0031c`；11a `0032a`；12a `0032c`；12b `0032d`；13a `0033a` |
| [卷二](https://github.com/kanripo/KR1i0009/blob/64654536a200c1fc3591dbe280c23720d4c118ad/imglist/KR1i0009_002.txt#L14-L26) | `WYG0213` | 7b `0050d`；8a `0051a`；10b `0052b`；11a `0052c`；13b `0053d` |
| [卷三](https://github.com/kanripo/KR1i0009/blob/64654536a200c1fc3591dbe280c23720d4c118ad/imglist/KR1i0009_003.txt#L51-L56) | `WYG0213` | 26a `0086a`；27a `0086c`；27b `0086d`；28b `0087b` |
| [卷二十六，位权](https://github.com/kanripo/KR1i0009/blob/64654536a200c1fc3591dbe280c23720d4c118ad/imglist/KR1i0009_027.txt#L5-L8) | `WYG0214` | 3a `0050c`；3b `0050d`；4a `0051a`；4b `0051b` |
| [卷二十六，开方](https://github.com/kanripo/KR1i0009/blob/64654536a200c1fc3591dbe280c23720d4c118ad/imglist/KR1i0009_027.txt#L53-L63) | `WYG0214` | 27a `0062c`；27b `0062d`；28a `0063a`；28b `0063b`；31a `0064c`；31b `0064d`；32a `0065a` |
| [卷二十六，积算](https://github.com/kanripo/KR1i0009/blob/64654536a200c1fc3591dbe280c23720d4c118ad/imglist/KR1i0009_027.txt#L71-L95) | `WYG0214` | 38a `0068a`；38b `0068b`；40b `0069b`；42b `0070b`；43b `0070d`；44a `0071a`；46a `0072a`；48a `0073a` |

卷二有两处待校。[10b 至 11a](https://github.com/kanripo/KR1i0009/blob/ea4a170ba7f90fe0b78b638de65e1c3e0645dd66/KR1i0009_002.txt#L218-L223)应钟正律先作「五微四纎」，下一算复述作「五微四微」。[13b](https://github.com/kanripo/KR1i0009/blob/ea4a170ba7f90fe0b78b638de65e1c3e0645dd66/KR1i0009_002.txt#L280-L283)应钟半律作「三寸六分四釐八毫六絲五忽七微七纎」，而[卷二十六 76b 至 77a](https://github.com/kanripo/KR1i0009/blob/ea4a170ba7f90fe0b78b638de65e1c3e0645dd66/KR1i0009_027.txt#L1778-L1784)折半所得作「二寸六分四釐八毫六絲五忽七微七纎」。保留两处原录，`D` 取自卷一及卷二十六的应钟倍律长数。
