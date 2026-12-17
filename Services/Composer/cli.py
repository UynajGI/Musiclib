"""Musiclib Composer SDK command line."""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

if __package__:
    from . import composer as c, release
    from .render import render
else:
    import composer as c
    import release
    from render import render


def dump(value: object, path: str | None = None) -> None:
    text = json.dumps(value, ensure_ascii=False, indent=2) + "\n"
    if path:
        target = Path(path); target.parent.mkdir(parents=True, exist_ok=True); target.write_text(text, encoding="utf-8")
    else:
        print(text, end="")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(prog="musiclib-composer")
    sub = parser.add_subparsers(dest="command", required=True)
    p = sub.add_parser("sample"); p.add_argument("name", choices=["quartet-32", "long-form", "song", "cross-tradition", "media"]); p.add_argument("output")
    p = sub.add_parser("prepare"); p.add_argument("text"); p.add_argument("--score"); p.add_argument("--output")
    p = sub.add_parser("import"); p.add_argument("format", choices=["musicxml", "midi", "lilypond"]); p.add_argument("input"); p.add_argument("output")
    for name in ('generate', 'continue_piece', 'compose'):
        p = sub.add_parser(name)
        if name == 'generate':
            p.add_argument('family'); p.add_argument('--material'); p.add_argument('--spec')
        else:
            p.add_argument('project')
        if name == 'compose':
            p.add_argument('--output')
        else:
            p.add_argument('output'); p.add_argument('--select', default='c1')
        p.add_argument('--backend', default='rule'); p.add_argument('--seed', type=int, default=0)
        p.add_argument('--chat-url'); p.add_argument('--model')
        p.add_argument('--count', type=int, default=2); p.add_argument('--width', type=int, default=4)
        p.add_argument('--timeout-ms', type=int, default=2000)
    p = sub.add_parser('select'); p.add_argument('project'); p.add_argument('candidates'); p.add_argument('id'); p.add_argument('output')
    p = sub.add_parser('rewrite-middle'); p.add_argument('project'); p.add_argument('output')
    p = sub.add_parser('revise'); p.add_argument('project'); p.add_argument('control'); p.add_argument('output')
    p = sub.add_parser('arrange'); p.add_argument('project'); p.add_argument('parts'); p.add_argument('output')
    p = sub.add_parser("audit"); p.add_argument("project")
    p = sub.add_parser("rewrite"); p.add_argument("project"); p.add_argument("candidate"); p.add_argument("--writable", required=True, help="JSON file containing event_id or voice/start/end scopes"); p.add_argument("--spec", help="JSON file containing the revised specification"); p.add_argument("--output", required=True)
    p = sub.add_parser("verify"); p.add_argument("project"); p.add_argument("--version")
    p = sub.add_parser('search-domain'); p.add_argument('spec'); p.add_argument('domain'); p.add_argument('--limit', type=int)
    p = sub.add_parser("compare"); p.add_argument("candidates")
    p = sub.add_parser("explain"); p.add_argument("project"); p.add_argument("--version"); p.add_argument("--event")
    p.add_argument('--brief',action='store_true')
    p = sub.add_parser("certificate"); p.add_argument("project"); p.add_argument("--version"); p.add_argument("--output", required=True)
    p = sub.add_parser("lean-certificate"); p.add_argument("project"); p.add_argument("--version"); p.add_argument("--output", required=True)
    p = sub.add_parser("replay"); p.add_argument("project"); p.add_argument("certificate")
    p = sub.add_parser("export"); p.add_argument("project"); p.add_argument("format", choices=["musicxml", "midi", "lilypond"]); p.add_argument("output"); p.add_argument("--version")
    p = sub.add_parser("migrate"); p.add_argument("project"); p.add_argument("--output", required=True)
    p = sub.add_parser("manifest"); p.add_argument("project"); p.add_argument("--output", required=True)
    p = sub.add_parser('render'); p.add_argument('project'); p.add_argument('output'); p.add_argument('--soundfont', required=True); p.add_argument('--bpm', type=int)
    p = sub.add_parser("package"); p.add_argument("project"); p.add_argument("output")
    p.add_argument('--inputs'); p.add_argument('--program')
    p = sub.add_parser('replay-package'); p.add_argument('package'); p.add_argument('--rebuild')
    p = sub.add_parser('rerun-package'); p.add_argument('package'); p.add_argument('--trusted-program')
    p = sub.add_parser('benchmark'); p.add_argument('--output', required=True); p.add_argument('--repeats',type=int,default=10); p.add_argument('--seed',type=int,default=0); p.add_argument('--max-nodes',type=int,default=50000); p.add_argument('--timeout-ms',type=int,default=120000); p.add_argument('--sizes',nargs='*')
    p = sub.add_parser('solve')
    p.add_argument('plan')
    p.add_argument('output')
    p.add_argument('--seed', type=int, default=0)
    p.add_argument('--order', default='smallest_domain')
    p.add_argument('--nodes', type=int, default=50000)
    p.add_argument('--solutions', type=int, default=4)
    p.add_argument('--checkpoint')
    p.add_argument('--resume')
    p.add_argument('--parent')
    args = parser.parse_args(argv)
    try:
        if args.command == 'benchmark':
            from Services.Composer.benchmark import main as benchmark_main
            options=['--output',args.output,'--repeats',str(args.repeats),'--seed',str(args.seed),
                     '--max-nodes',str(args.max_nodes),'--timeout-ms',str(args.timeout_ms)]
            if args.sizes:
                options.extend(['--sizes',*args.sizes])
            return benchmark_main(options)
        if args.command == 'solve':
            from Services.Composer import Plan, solve
            plan = Plan.restore(json.loads(Path(args.plan).read_bytes()))
            saved = json.loads(Path(args.resume).read_bytes()) if args.resume else None
            result = solve(plan, order=args.order, seed=args.seed, max_nodes=args.nodes,
                           max_solutions=args.solutions, resume=saved, save_state=bool(args.checkpoint))
            if args.checkpoint:
                dump(result.checkpoint, args.checkpoint)
            dump(dict(stop=result.record['stop'], status=result.record['status'], metrics=result.metrics))
            if not result.feasible:
                return 3
            parent = c.read_project(args.parent) if args.parent else None
            c.write_project(result.select(result.best_explored[0]).commit(parent), args.output)
        elif args.command == "sample": c.write_project(c.make_sample(args.name), args.output)
        elif args.command == 'revise':
            project = c.read_project(args.project)
            c.revise(project, args.control)
            c.write_project(project, args.output)
        elif args.command in ('generate', 'continue_piece', 'compose', 'select', 'arrange', 'rewrite-middle'):
            def load(path):
                return json.loads(Path(path).read_text(encoding='utf-8')) if path else None
            if args.command in ('generate', 'continue_piece', 'compose'):
                options = dict(seed=args.seed, backend_name=args.backend, count=args.count,
                               width=args.width, timeout_ms=args.timeout_ms)
                if args.chat_url or args.model:
                    if args.backend != 'llm' or not args.chat_url or not args.model:
                        raise ValueError('use --backend llm with both --chat-url and --model')
                    import os
                    options['adapters'] = c.chat_adapters(args.chat_url, args.model, os.environ.get('COMPOSER_CHAT_KEY'))
            if args.command == 'generate':
                project = c.generate(args.family, material=load(args.material), spec=load(args.spec),
                                   candidate_id=args.select, **options)
            else:
                project = c.read_project(args.project)
            if args.command == 'compose':
                dump(c.compose(project, **options), args.output)
                return 0
            if args.command == 'continue_piece':
                c.continue_piece(project, candidate_id=args.select, **options)
            if args.command == 'select':
                c.select(project, load(args.candidates), args.id)
            if args.command == 'arrange':
                c.arrange(project, 'orchestra' if args.parts == 'orchestra' else load(args.parts))
            if args.command == 'rewrite-middle':
                c.rewrite_middle(project)
            c.write_project(project, args.output)
        elif args.command == 'audit':
            project = c.read_project(args.project); version = c.current(project)
            errors, evidence = c.verify_rules(version['score'], version['spec'])
            dump({'schema_version': project['schema_version'], 'project_id': project['project_id'],
                  'version_id': version['version_id'], 'score_sha256': version['score_sha256'],
                  'spec_sha256': version['spec_sha256'], 'rule_errors': errors, 'rule_evidence': evidence,
                  'axiom_audit': 'Lean axiom audit pending remote execution'})
        elif args.command == "prepare":
            score = json.loads(Path(args.score).read_text(encoding="utf-8")) if args.score else None
            result = c.prepare(args.text, score)
            if args.output:
                if score is not None: c.write_project(result, args.output)
                else: dump(result, args.output)
            else: dump(result)
        elif args.command == "import":
            score = c.import_score(args.input, args.format)
            project = c.new_project(Path(args.input).stem, score, {"controls": {k: [] for k in c.ALLOWED_CONTROLS}, "rules": []}, {"import": args.format})
            c.write_project(project, args.output)
        elif args.command == 'rewrite':
            project = c.read_project(args.project); candidate = json.loads(Path(args.candidate).read_text(encoding="utf-8")); scopes = json.loads(Path(args.writable).read_text(encoding="utf-8"))
            revised_spec = json.loads(Path(args.spec).read_text(encoding="utf-8")) if args.spec else None
            c.rewrite(project, candidate["score"], writable=scopes, spec=revised_spec); c.write_project(project, args.output)
        elif args.command == "verify":
            v = c.current(c.read_project(args.project), args.version)
            result = c.verify(v['score'], v['spec']); dump(result)
            return int(result['status'] != 'passed')
        elif args.command == 'search-domain':
            spec = json.loads(Path(args.spec).read_text(encoding='utf-8'))
            domain = json.loads(Path(args.domain).read_text(encoding='utf-8'))
            dump(c.search_domain(spec, domain, limit=args.limit))
        elif args.command == "compare": dump(c.compare(json.loads(Path(args.candidates).read_text(encoding="utf-8"))))
        elif args.command == "explain":
            version = c.current(c.read_project(args.project),args.version)
            dump(c.explain_event(version,args.event) if args.brief else c.explain(version,args.event))
        elif args.command == "certificate":
            project = c.read_project(args.project); dump(c.certificate_bundle(project, args.version), args.output)
        elif args.command == "lean-certificate":
            project = c.read_project(args.project); target = Path(args.output); target.parent.mkdir(parents=True, exist_ok=True)
            target.write_text(c.generate_lean_certificate(project, args.version), encoding="utf-8")
        elif args.command == "replay": dump(c.replay_bundle(json.loads(Path(args.certificate).read_text(encoding="utf-8")), c.read_project(args.project)))
        elif args.command == "export":
            project = c.read_project(args.project); version = c.current(project, args.version)
            Path(args.output).parent.mkdir(parents=True, exist_ok=True)
            payload, report = c.exchange(version,args.format)
            Path(args.output).write_bytes(payload)
            dump(report)
        elif args.command == "migrate":
            source = json.loads(Path(args.project).read_text(encoding='utf-8'))
            dump(c.migration(source)['project'], args.output)
        elif args.command == "manifest":
            project = c.read_project(args.project); certificate = c.certificate_bundle(project)
            dump(c.package_manifest(project, {"certificate.json": json.dumps(certificate, sort_keys=True).encode()}), args.output)
        elif args.command == "render":
            dump(render(c.read_project(args.project), args.output, args.soundfont, args.bpm))
        elif args.command == "package":
            inputs = json.loads(Path(args.inputs).read_bytes()) if args.inputs else None
            release.package(c.read_project(args.project), args.output, inputs=inputs, program=args.program)
        elif args.command == 'rerun-package':
            dump(release.rerun(args.package, trusted_program=args.trusted_program))
        elif args.command == 'replay-package':
            dump(release.replay(args.package, args.rebuild))
        return 0
    except (ValueError, OSError, RuntimeError, KeyError) as error:
        parser.exit(2, f"musiclib-composer: {error}\n")


if __name__ == "__main__":
    raise SystemExit(main())
