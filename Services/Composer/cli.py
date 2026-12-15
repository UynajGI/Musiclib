"""Musiclib Composer SDK command line."""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

from composer import (ALLOWED_CONTROLS, export_version, certificate_bundle, compare, compose,
                      arrange, continue_piece, generate, revise, rewrite_middle, select,
                      current, explain, export_score, generate_lean_certificate, import_score, make_sample, migration,
                      new_project, package_manifest, prepare, read_project, replay_bundle, replay_delivery,
                      rewrite, verify, write_project)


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
    p = sub.add_parser("rewrite"); p.add_argument("project"); p.add_argument("candidate"); p.add_argument("--writable", required=True, help="JSON file containing event_id or voice/start/end scopes"); p.add_argument("--output", required=True)
    p = sub.add_parser("verify"); p.add_argument("project"); p.add_argument("--version")
    p = sub.add_parser('search-domain'); p.add_argument('spec'); p.add_argument('domain'); p.add_argument('--limit', type=int)
    p = sub.add_parser("compare"); p.add_argument("candidates")
    p = sub.add_parser("explain"); p.add_argument("project"); p.add_argument("--version"); p.add_argument("--event")
    p = sub.add_parser("certificate"); p.add_argument("project"); p.add_argument("--version"); p.add_argument("--output", required=True)
    p = sub.add_parser("lean-certificate"); p.add_argument("project"); p.add_argument("--version"); p.add_argument("--output", required=True)
    p = sub.add_parser("replay"); p.add_argument("project"); p.add_argument("certificate")
    p = sub.add_parser("export"); p.add_argument("project"); p.add_argument("format", choices=["musicxml", "midi", "lilypond"]); p.add_argument("output"); p.add_argument("--version")
    p = sub.add_parser("migrate"); p.add_argument("project"); p.add_argument("--output", required=True)
    p = sub.add_parser("manifest"); p.add_argument("project"); p.add_argument("--output", required=True)
    p = sub.add_parser('render'); p.add_argument('project'); p.add_argument('output'); p.add_argument('--soundfont', required=True); p.add_argument('--bpm', type=int)
    p = sub.add_parser("package"); p.add_argument("project"); p.add_argument("output")
    p = sub.add_parser('replay-package'); p.add_argument('package'); p.add_argument('--rebuild')
    args = parser.parse_args(argv)
    try:
        if args.command == "sample": write_project(make_sample(args.name), args.output)
        elif args.command == 'revise':
            project = read_project(args.project)
            revise(project, args.control)
            write_project(project, args.output)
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
                    from composer import chat_adapters
                    options['adapters'] = chat_adapters(args.chat_url, args.model, os.environ.get('COMPOSER_CHAT_KEY'))
            if args.command == 'generate':
                project = generate(args.family, material=load(args.material), spec=load(args.spec),
                                   candidate_id=args.select, **options)
            else:
                project = read_project(args.project)
            if args.command == 'compose':
                dump(compose(project, **options), args.output)
                return 0
            if args.command == 'continue_piece':
                continue_piece(project, candidate_id=args.select, **options)
            if args.command == 'select':
                select(project, load(args.candidates), args.id)
            if args.command == 'arrange':
                arrange(project, 'orchestra' if args.parts == 'orchestra' else load(args.parts))
            if args.command == 'rewrite-middle':
                rewrite_middle(project)
            write_project(project, args.output)
        elif args.command == 'audit':
            project = read_project(args.project); version = current(project)
            from composer import verify_rules
            errors, evidence = verify_rules(version['score'], version['spec'])
            dump({'schema_version': project['schema_version'], 'project_id': project['project_id'],
                  'version_id': version['version_id'], 'score_sha256': version['score_sha256'],
                  'spec_sha256': version['spec_sha256'], 'rule_errors': errors, 'rule_evidence': evidence,
                  'axiom_audit': 'Lean axiom audit pending remote execution'})
        elif args.command == "prepare":
            score = json.loads(Path(args.score).read_text(encoding="utf-8")) if args.score else None
            result = prepare(args.text, score)
            if args.output:
                if score is not None: write_project(result, args.output)
                else: dump(result, args.output)
            else: dump(result)
        elif args.command == "import":
            score = import_score(args.input, args.format)
            project = new_project(Path(args.input).stem, score, {"controls": {k: [] for k in ALLOWED_CONTROLS}, "rules": []}, {"import": args.format})
            write_project(project, args.output)
        elif args.command == 'rewrite':
            project = read_project(args.project); candidate = json.loads(Path(args.candidate).read_text(encoding="utf-8")); scopes = json.loads(Path(args.writable).read_text(encoding="utf-8"))
            rewrite(project, candidate["score"], writable=scopes); write_project(project, args.output)
        elif args.command == "verify":
            v = current(read_project(args.project), args.version)
            result = verify(v['score'], v['spec']); dump(result)
            return int(result['status'] != 'passed')
        elif args.command == 'search-domain':
            from composer import search_domain
            spec = json.loads(Path(args.spec).read_text(encoding='utf-8'))
            domain = json.loads(Path(args.domain).read_text(encoding='utf-8'))
            dump(search_domain(spec, domain, limit=args.limit))
        elif args.command == "compare": dump(compare(json.loads(Path(args.candidates).read_text(encoding="utf-8"))))
        elif args.command == "explain":
            project = read_project(args.project); dump(explain(current(project, args.version), args.event))
        elif args.command == "certificate":
            project = read_project(args.project); dump(certificate_bundle(project, args.version), args.output)
        elif args.command == "lean-certificate":
            project = read_project(args.project); target = Path(args.output); target.parent.mkdir(parents=True, exist_ok=True)
            target.write_text(generate_lean_certificate(project, args.version), encoding="utf-8")
        elif args.command == "replay": dump(replay_bundle(json.loads(Path(args.certificate).read_text(encoding="utf-8")), read_project(args.project)))
        elif args.command == "export":
            project = read_project(args.project); version = current(project, args.version)
            Path(args.output).parent.mkdir(parents=True, exist_ok=True)
            Path(args.output).write_bytes(export_version(version, args.format))
        elif args.command == "migrate":
            source = json.loads(Path(args.project).read_text(encoding='utf-8'))
            dump(migration(source)['project'], args.output)
        elif args.command == "manifest":
            project = read_project(args.project); certificate = certificate_bundle(project)
            dump(package_manifest(project, {"certificate.json": json.dumps(certificate, sort_keys=True).encode()}), args.output)
        elif args.command == "render":
            from render import render
            dump(render(read_project(args.project), args.output, args.soundfont, args.bpm))
        elif args.command == "package":
            from release import package
            package(read_project(args.project), args.output)
        elif args.command == 'replay-package':
            from release import replay
            dump(replay(args.package, args.rebuild))
        return 0
    except (ValueError, OSError, RuntimeError, KeyError) as error:
        parser.exit(2, f"musiclib-composer: {error}\n")


if __name__ == "__main__":
    raise SystemExit(main())
