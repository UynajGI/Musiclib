import argparse
import json
from pathlib import Path

from Services.Composer import Plan, current, evidence_coverage, read_project
from Services.Composer.generator_check import midi
from Services.Composer.generator_plan import boundary, pair, q


def _spec(package, parameters, basis, requires, search, extraction, support='certificate'):
    return dict(package=package, parameters=parameters.split(), basis=basis, requires=requires,
                search=search, extraction=extraction, support=support)


def catalog():
    hard = '硬约束'
    weighted = '硬约束传播或软约束按违反次数计费'
    rules = {
        'form_length': _spec('U1', 'meter meters pickup bars', '有理时值加法与小节边界', '各声部有事件',
                             '限定结构时长', '逐声部累加全部音符和休止时值'),
        'range': _spec('U1', 'parts', '声部实音上下界', '声部已指定音域', '限制音高域', '投影每个实音的 MIDI 键号'),
        'relative_transform': _spec('U1', 'part index reference value direction', '调内音级、和弦位置或前音半音差',
                                    '显式相对音及其上下文', hard, '按起音定位实音，调式和和弦域由工程提供'),
        'part_downbeat': _spec('U1', 'part bar slot', '独立节拍的强拍和弦音', '声部拍号与和声轨', hard,
                               '按声部小节线定位起音，核对所在和声时段'),
        'material_binding': _spec('U1', 'bindings', '材料身份与长度适配', '绑定素材', '展开为事件域',
                                  '实谱与工程绑定记录对照', 'python_only'),
        'rhythm_map': _spec('U1', 'rhythms', '分小节节奏域', '指定节奏候选', '结构选择',
                            '按小节核对时值、休止和材料', 'python_only'),
        'material': _spec('U1', 'part choices', '固定材料', '给定声部事件序列', '匹配音高与时值',
                          '对照实谱音高、拼写、时值和休止'),
        'rhythm': _spec('U1', 'part bar choices', '小节节奏域', '指定节奏方案', '选择可行音型',
                        '按小节重读事件，检查至少一项匹配'),
        'edit_lock': _spec('U2', 'parent windows fields', '编辑窗口外属性保留', '存在父版本', '冻结未开放字段',
                           '按投影身份对照父谱、音高、时值、休止与起音'),
        'motion': _spec('U2', 'part weight', '相邻实音半音距离之和', '声部有移动偏好', '加权代价',
                        '去休止后逐对计算绝对音高差，核对半音总数与有理代价'),
        'lexicographic_objective': _spec('U2', 'priorities', '非负有理代价的词典序', '软规则分组', '候选排序',
                                         '按组累加复算代价', 'python_only'),
        'domain_optimality': _spec('U2', 'domains budget order', '有限域最优性', '搜索域与停止记录',
                                   '枚举及剪枝', '单份实谱缺少搜索空间证据', 'uncovered'),
        'resume': _spec('U2', 'seed order checkpoint', '断点恢复与确定性重放', '有搜索记录', '恢复搜索',
                        '需比对搜索记录和结果', 'python_only'),
        'parallel-perfect': _spec('U3', 'profile parts weight', '平行完全音程', '两个声部连续共同发声且都换音',
                                  weighted, '从相邻共同发声窗口提取两对拼写音高'),
        'grammar': _spec('U3', 'part bar grammar', '小节文法可接受性', '有硬文法及可选展开', '结构与音高约束',
                         '切出小节事件与候选展开核对'),
        'phrase': _spec('U3', 'part section grammar', '乐句文法可接受性', '乐段与乐句文法', '生成乐句候选',
                        '切出整段事件核对展开'),
        'contour': _spec('U3', 'part section peak ending', '旋律轮廓', '指定片段有实音', hard, '提取音高序列和落点'),
        'actual_bass': _spec('U3', 'parts schedule', '和声起点最低音为根音', '启用根音控制', hard,
                             '取各和声起点的最低实音与根音表对照'),
        'root': _spec('U3', 'part schedule downbeats', '指定声部奏根音', '根音控制指定声部', hard,
                      '检查实音起点与小节线上持续的音'),
        'sonority_and_inversion': _spec('U3', 'start end key choices', '和弦构成与转位', '普通和声轨', hard,
                                        '按时段提取同时发声的音及最低音'),
        'lead_sheet': _spec('U3', 'start end key choices', '和弦符号伴奏', '给定和弦时段', hard,
                            '核对每段起点最低音与全部重叠实音的和弦归属'),
        'pedal_bass': _spec('U3', 'part', '持续低音', '指定低音声部', hard, '提取低音事件及和声关系'),
        'function': _spec('U3', 'beat left right', '功能和声连接', '启用功能和声且有相邻时段', hard,
                          '核对边界实音及两侧和声分析'),
        'suspension': _spec('U3', 'slot part beat end', '延留的准备、保持与解决', '指定和声边界与声部', hard,
                            '提取跨界持续音和后继解决音'),
        'resolution': _spec('U3', 'beat part left right', '倾向音解决', '相邻和声及参与声部', hard,
                            '提取边界两侧事件和适用的延留解决音'),
        'cadence': _spec('U3', 'form left right', '全曲终止式', '指定终止与末两段和声', hard, '核对末两和声及落点'),
        'polyphony': _spec('U3', 'parts meter meters pickup', '声部对位关系', '两个声部有共同发声窗口', hard, '提取共同发声声部对'),
        'strict_satb': _spec('U3', 'parts cadence', '严格四部和声', '四声部与分段和声', hard,
                              '按共同发声窗口提取四声部、调性及和声'),
        'first_species': _spec('U3', 'part cantus motion max_perfect', '第一类对位', '指定定旋律和对位声部', hard,
                                '检查逐音对应、音程与首尾条件'),
        'native_path_and_cycle': _spec('U3', 'degrees ascending descending cycle landing', '旋法路径与周期落点',
                                       '原生音级标记', hard, '投影音级、时刻、实音和允许的后继集合'),
        'return': _spec('U4', 'source target fields transpose', '主题回归', '存在关联片段', hard,
                        '按选定字段对照源段、目标段与移调量'),
        'motive': _spec('U4', 'part target start end at stretch reverse transpose anchors', '动机变换与骨干音对应',
                        '源窗口与目标窗口已定位', hard, '提取两窗事件及骨干、遗漏和自由位置'),
        'section_cadence': _spec('U4', 'section form', '分段终止式', '段末和声边界已知', hard,
                                 '在工程给定边界复核和声及实音落点'),
        'attack_count': _spec('U4', 'part section minimum maximum', '起音密度', '指定段与声部', hard,
                              '计数段内实音起点'),
        'sounding_parts': _spec('U4', 'section minimum maximum', '织体密度', '指定段落', hard,
                                '逐共同发声窗口统计活动声部'),
        'frame': _spec('U4', 'fps cues', '提示点同步', '提示点与演奏时钟', hard, '核对实际起音与目标帧'),
        'transition': _spec('U4', 'edges', '段落接缝', '给定切换边', hard, '核对出入段边界事件'),
        'texture': _spec('U5', 'part section role', '声部织体角色', '指定角色与片段', hard, '提取段内事件'),
        'pattern': _spec('U5', 'part section pattern', '伴奏节奏型', '指定伴奏模式', '展开模式并约束候选',
                         '按小节对照模式和实际事件'),
        'chair': _spec('U5', 'part desk technique', '固定乐器音域', '指定固定配器', hard, '逐声部提取实音'),
        'active_and_in_range': _spec('U5', 'part range', '乐器活动与音域', '有乐器模型', hard,
                                     '检查至少一个实音并核对音域'),
        'lyric_onsets': _spec('U5', 'part onsets', '歌词起音对齐', '有歌词对位', hard, '核对歌词位置与实际起音'),
        'lyric_text': _spec('U5', 'part lyrics', '歌词文本一致性', '有歌词对位', hard, '比对音符来源与歌词', 'python_only'),
        'string_fingering': _spec('U5', 'player fingerings', '弦号、指位、同时占用与换把', '取得指法见证', hard,
                                  '从实谱核对指法见证，演奏时钟由程序提供'),
        'workload': _spec('U5', 'player workloads', '滑动时间窗内累计演奏时长', '指定演奏者负荷', hard,
                          '按演奏时钟合并各声部发声区间'),
        'instrument_change': _spec('U5', 'player parts change_ms', '换乐器间隔', '同一演奏者使用不同乐器', hard,
                                   '按演奏时钟比较两轨实际发声区间'),
    }
    for kind, theory, condition, extract in [
        ('pitch', '音高集合', '单声部实音', '逐音提取键号'),
        ('melodic', '旋律音程', '同声部连续实音', '提取相邻实音差'),
        ('vertical', '纵向音程', '双声部共同发声', '提取声部间音高差'),
        ('sonority', '多声部音响集合', '指定声部共同发声', '按声部顺序提取音高元组'),
        ('leap-recovery', '跳进后反向级进', '三个连续拼写实音', '提取相邻三音的拼写与方向'),
    ]:
        fields = 'parts section weight' if kind == 'leap-recovery' else 'parts section weight allowed modulo_octave'
        rules[kind] = _spec('U2', fields, theory, condition, weighted, extract)
    for kind, params, theory, condition, extract in [
        ('scale', 'part key', '调内音集合', '指定调区与声部', '按起音定位各实音所在调区'),
        ('downbeat', 'part meter', '强拍和弦音', '有适用小节线', '排除弱起，提取小节线上的实音'),
        ('final', 'part degree', '末音音级', '指定声部与落音音级', '提取末个实音及其局部调性'),
        ('harmony_at', 'bars values', '和声位置锁定', '指定和声时段', '核对所选和声符号和锁定值'),
    ]:
        rules[kind] = _spec('U3', params, theory, condition, hard, extract,
                            'plan_dependent' if kind == 'harmony_at' else 'certificate')
    rules['local_scale_domains'] = _spec('U3', 'key regions', '局部调区音阶', '调内音或末音规则', '确定音级域',
                                        '按调区投影音阶与音级', 'python_only')
    rules['score_boundaries_and_chord_domains'] = _spec('U3', 'meter pickup track', '全谱小节线与和弦音',
                                                        '普通强拍规则', '确定强拍域', '投影强拍与和声', 'python_only')
    for kind, params, theory, condition, extract in [
        ('path_boundary', 'path', '播放边界完整性', '路径有实音', '检查发声事件是否跨选段边界'),
        ('path_breath', 'path breath_seconds', '连续吹奏上限', '指定换气模型', '按演奏者合并连续发声'),
        ('path_instrument_change', 'path parts change_ms', '路径换乐器间隔', '存在跨乐器事件', '提取换乐器区间'),
        ('path_workload', 'path player workloads', '路径负荷', '指定负荷模型', '按路径展开重复段落并计算负荷'),
        ('path_playability', 'path check_players', '路径可奏性', '已启用路径检查', '汇总边界、换气、换乐器与负荷'),
    ]:
        rules[kind] = _spec('U5', params, theory, condition, hard, extract)
    for package, kinds, params, theory, search, extract in [
        ('U1', 'allocation_identity', 'names parts', '声部归属', '固定声部', '对照工程身份与声部序号'),
        ('U1', 'rhythm_boundaries', 'meters pickup', '节奏窗口', '确定小节时段', '按总谱拍号和弱起计算边界'),
        ('U1', 'material_event_identity_and_metadata', 'lines bindings', '固定事件', '限制事件域', '核对事件标识和绑定元数据'),
        ('U1', 'material_scale_and_chord_domains', 'track key', '相对音域', '约束音级', '解析调区和和声'),
        ('U2', 'edit_event_identity edit_event_metadata edit_part_assignment edit_harmony', 'edit',
         '父版本对应关系', '限制修改范围', '核对事件标识、元数据、声部分配与和声'),
        ('U1', 'relative_scale_and_chord_domains part_boundaries_and_chord_domains', 'key track part_meters',
         '调式、和弦与小节坐标', '预计算域', '由工程解析上下文'),
        ('U3', 'production_expansion selected_derivation', 'grammars phrases', '文法推导路径', '展开与选择', '核对推导记录'),
        ('U3', 'root_schedule', 'track', '根音时间表', '和声选择', '由和声分析提供根音'),
        ('U3', 'figure_resolution figure_motion figure_spacing figure_distribution', 'figured',
         '数字低音配音', hard, '核对解决、移动、间距及分布'),
        ('U3', 'full_cadence', 'cadence', '完整终止条件', '按计划启用', '缺少完整终止证据'),
        ('U4', 'section_connections section_bounds_and_chord_domains media_path_section_bounds', 'sections groups track',
         '分层结构边界', '固定段落边界', '从工程读取段落和调区，定位实谱事件'),
        ('U5', 'performance performance_clock', 'performance tempo', '谱面时刻与演奏时钟', '映射为演奏时间', '按速度与偏移换算'),
        ('U5', 'player_assignment playability written_pitch', 'ensemble', '演奏者分配、可奏性与移调', '分配及检查', '按模型核对演奏轨'),
        ('U5', 'string_fingering_search', 'fingerings', '有限指法域', '搜索见证', '需独立指法搜索记录'),
        ('U5', 'sustain_pedal', 'performance.sustain', '踏板控制', '演奏映射', '按时钟换算踏板区间'),
        ('U5', 'listening', 'audio', '听感评估', '无', '需独立听评'),
    ]:
        for kind in kinds.split():
            support = 'uncovered' if kind in ('full_cadence', 'listening') else 'python_only'
            rules[kind] = _spec(package, params, theory, f'工程提供 {params}', search, extract, support)
    return rules


def _base_rows(data, score, coverage, audit):
    totals = []
    keys = []
    for part, voice in zip(data['names'], score['voices'], strict=True):
        totals.append(dict(part=part, total=pair(sum(q(e['duration']) for e in voice))))
        keys.extend(dict(part=part, index=i, id=e['id'], key=midi(e))
                    for i, e in enumerate(voice) if e['pitch'] is not None)
    for kind, declaration, params, instances in [
        ('form_length', 'form_checked', dict(expected=pair(boundary(data, data['bars']))), totals),
        ('range', 'allocation_checked', data['parts'], keys),
    ]:
        if declaration not in coverage['declarations']:
            continue
        hits = [v for v in coverage['violations'] if v['kind'] == kind]
        count = len(instances)
        yield dict(rule=dict(id=kind, kind=kind, parameters=params, severity='hard'), generation='hard',
                   instances=instances, count=count, truth=not hits if count else None, violations=len(hits), cost=[0, 1] if count else None,
                   declaration=declaration, audit=coverage['audit'], source='generator_check.verify_plan', findings=hits,
                   axioms=audit['axioms']['ComposerProof.' + declaration] if audit is not None else None)


def rule_matrix(plan, score, harmony, *, audit=None):
    coverage = evidence_coverage(plan, score, harmony, audit=audit)
    rows = catalog()
    for row in rows.values():
        row.update(checks=[], scope=[], program='not_reported', audit='not_reported')
    unmapped = []
    linked = set()
    for check in [*coverage['rules'], *_base_rows(plan.data, score, coverage, audit)]:
        rule = check['rule']
        kind = rule.get('kind', rule['id'])
        if kind not in rows:
            unmapped.append(check)
            continue
        rows[kind]['checks'].append(check)
        if check['declaration']:
            linked.add(check['declaration'])
    if 'path_breath_checked' in coverage['declarations'] and not any(
            cfg['model']['breath_seconds'] for cfg in plan.data['ensemble'].values()):
        rows['path_breath'].update(program='not_applicable', declaration='path_breath_checked', audit=coverage['audit'])
        linked.add('path_breath_checked')
    scopes = coverage['scope']
    aliases = dict.fromkeys(('Harmony.cadentialScore', 'Harmony.checks', 'regionalChorale'), 'strict_satb')
    for part in plan.data['names']:
        aliases['Instruments.Chair.valid:' + part] = 'chair'
    for kind, row in rows.items():
        for check in row['checks']:
            if kind == 'attack_count':
                aliases[check['rule']['id'].replace('density_', 'density:')] = kind
            if kind == 'polyphony':
                left, right = check['rule']['parameters']['parts']
                aliases[f"Polyphony.PairValid:{plan.data['names'].index(left)}:{plan.data['names'].index(right)}"] = kind
            rule = check['rule']
            if rule.get('kind') in ('pitch', 'vertical', 'melodic', 'sonority', 'leap-recovery'):
                aliases['rule:' + rule['id']] = kind
                continue
            aliases[rule['id']] = kind
            if check['declaration']:
                aliases[check['declaration'].removesuffix('_checked')] = kind
    unlinked_scope = []
    for key, names in scopes.items():
        for name in names:
            kind = aliases.get(name, name.partition(':')[0])
            if kind not in rows:
                unlinked_scope.append(dict(scope=key, name=name))
            elif key not in rows[kind]['scope']:
                rows[kind]['scope'].append(key)
    for row in rows.values():
        checks = row['checks']
        if not checks:
            continue
        statuses = {check['audit'] for check in checks}
        row['audit'] = next(iter(statuses)) if len(statuses) == 1 else 'mixed'
        row['program'] = 'evaluated' if all(c['count'] and c['truth'] is not None for c in checks) else 'incomplete'
    missing_controls = [r for r in plan.data['controls'] if not rows.get(r['kind'], {}).get('checks')]
    missing = list(coverage['missing'])
    if rows['range']['program'] == 'incomplete':
        missing.append(dict(rule='range', reason='no_applicable_events'))
    compliance = coverage['compliance']
    if compliance == 'passed' and missing:
        compliance = 'incomplete'
    return dict(version=1, plan_sha256=coverage['plan_sha256'], score_sha256=coverage['score_sha256'], harmony=harmony,
                rows=rows, scope=scopes, compliance=compliance, audit=coverage['audit'],
                violations=coverage['violations'], missing=missing, missing_controls=missing_controls,
                unmapped_rules=unmapped, unlinked_scope=unlinked_scope,
                unlinked_declarations=sorted(set(coverage['declarations']) - linked))


def main():
    parser = argparse.ArgumentParser(description='列出 U1–U5 规则或复核原生工程当前版本的证据。')
    parser.add_argument('project', type=Path, nargs='?')
    parser.add_argument('--audit', type=Path)
    args = parser.parse_args()
    if args.audit and not args.project:
        parser.error('--audit 需要原生工程')
    if args.project:
        version = current(read_project(args.project))
        generator = version['spec']['generator']
        audit = json.loads(args.audit.read_text(encoding='utf-8')) if args.audit else None
        result = rule_matrix(Plan.restore(generator['plan']), version['score'], generator['harmony'], audit=audit)
    else:
        result = dict(version=1, rows=catalog(), audit='not_run')
    print(json.dumps(result, ensure_ascii=False, indent=2))


if __name__ == '__main__':
    main()
