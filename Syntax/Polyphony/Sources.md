# 复调分析的依据与适用范围

## 自由对位

*Open Music Theory* 的 [Introduction to Species Counterpoint](https://viva.pressbooks.pub/openmusictheory/chapter/species-counterpoint/) 区分低声部参与的纯四度和上方声部间的纯四度，并说明平行五度与八度。[Embellishing Tones](https://viva.pressbooks.pub/openmusictheory/chapter/embellishing-tones/) 以引入、离开、方向和拍位区分经过音、辅助音、倚音、逸音、延留音及先现音。

`Ornaments.lean` 从 `Syntax.RuleSet.timeline` 提取所有声部音符及休止的起止时刻。相邻时间点形成左闭右开区间，发声音携带声部编号、事件编号、拼写和起点。每对声部分别检查，第三声部的移动若未改变该对事件或协和性，就合并相邻区间。休止中断前后关系。任一方均可承担不协和音，前后两端均须协和。级进要求谱面相邻字母且同方向相距一或两个半音，跳进至少跨两个字母级、三个半音。

| 类别 | 中间拍位 | 旋律条件 | 另一声部 |
|---|---|---|---|
| 经过音 | 弱 | 同向两次级进 | 保持音高 |
| 辅助音 | 弱 | 级进后返回原音 | 保持音高 |
| 倚音 | 强 | 跳进后反向级进 | 解决时保持音高 |
| 逸音 | 弱 | 级进后反向跳进 | 保持音高 |
| 延留音 | 强 | 同一事件从准备位置持续，随后下行级进 | 延留时改变，解决时保持 |
| 先现音 | 弱 | 提前发音，和声改变时保持或同音再奏 | 先现时保持，随后改变 |

强弱均与左右两个位置严格比较。表中选择了便于直接核对的典型形式，省略重拍经过音、连续不协和、延留装饰性解决和其他变体。`inspectPair` 给出所有不协和位置、两个原事件索引及匹配结果。`Free` 要求拍号时长相符，每条声部实际与另一条声部同时发声过，所有声部对均无未解决的不协和及连续同向纯五度或同度、八度。声部可有不同节奏、休止与长度。

`Free.lean` 的 `Coordinated` 另选三个声部与两个时间点，检查声部次序、完整大小三和弦原位或第一转位，以及一音保持、两音反向进行。这是一个具体的三声部连接练习。`shift` 中 G3–C4 的纯四度在 E3 上方成立，删掉 E3 后该四度涉及最低音，判定随之改变。

## 卡农和双重赋格

明尼苏达大学开放教材 [Composing Canons](https://open.lib.umn.edu/musiccomposition/chapter/composing-canons/) 讨论严格模仿。`Canon.lean` 检查给定完整主题的等时距进入。先行声部与每个追随声部必须互异，进入时距为正且小于主题长度，移调使用字母级数和半音数。`Canon.overlap` 证明相邻追随声部在时间上交叠。检验对象是指定主题的各次完整陈述，不限制其前后乐句。

Percy Goetschius 在 [The Double-Fugue，第十五章，第 161、165、167 节](https://playablebook.com/applied-counterpoint/sections/17-chapter-xv-the-double-fugue/) 讨论两主题结合、独立呈示及同时呈示。`DoubleFugue.lean` 取先后分别呈示、再同时结合的一种两声部形式。每次呈示均有主题与答题，沿用 [Fugue.lean](../Counterpoint/Fugue.lean) 的守音与守调规则。两个主题在相对首音的音程或音符时值上至少有一处差异，排除单纯移调。结合段要求两声部同时起止，逐事件核对原谱并在抽出的两条声部上执行 `Free`。`jointMeter` 只描述结合段。呈示中的其他材料、全曲调性布局、插部、再现及同时呈示的另一类双重赋格均留给其他判据。

本目录的谱例是为比较正反条件编写的短谱。声部与事件序号从 0 开始，事件序号包含休止，时间单位为四分音符。
