"""Musiclib Composer SDK command line."""

from __future__ import annotations

import argparse
import json
import sys
import zipfile
from pathlib import Path

from composer import (ALLOWED_CONTROLS, canonical, export_version, certificate_bundle, compare, compose,
                      arrange, continue_piece, generate, rewrite_middle, select,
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
        p.add_argument('--count', type=int, default=2); p.add_argument('--width', type=int, default=4)
        p.add_argument('--timeout-ms', type=int, default=2000)
    p = sub.add_parser('select'); p.add_argument('project'); p.add_argument('candidates'); p.add_argument('id'); p.add_argument('output')
    p = sub.add_parser('rewrite-middle'); p.add_argument('project'); p.add_argument('output')
    p = sub.add_parser('arrange'); p.add_argument('project'); p.add_argument('parts'); p.add_argument('output')
    p = sub.add_parser("audit"); p.add_argument("project")
    p = sub.add_parser("rewrite"); p.add_argument("project"); p.add_argument("candidate"); p.add_argument("--writable", required=True, help="JSON file containing event_id or voice/start/end scopes"); p.add_argument("--output", required=True)
    p = sub.add_parser("verify"); p.add_argument("project"); p.add_argument("--version")
    p = sub.add_parser("compare"); p.add_argument("candidates")
    p = sub.add_parser("explain"); p.add_argument("project"); p.add_argument("--version"); p.add_argument("--event")
    p = sub.add_parser("certificate"); p.add_argument("project"); p.add_argument("--version"); p.add_argument("--output", required=True)
    p = sub.add_parser("lean-certificate"); p.add_argument("project"); p.add_argument("--version"); p.add_argument("--output", required=True)
    p = sub.add_parser("replay"); p.add_argument("project"); p.add_argument("certificate")
    p = sub.add_parser("export"); p.add_argument("project"); p.add_argument("format", choices=["musicxml", "midi", "lilypond"]); p.add_argument("output"); p.add_argument("--version")
    p = sub.add_parser("migrate"); p.add_argument("project"); p.add_argument("--output", required=True)
    p = sub.add_parser("manifest"); p.add_argument("project"); p.add_argument("--output", required=True)
    p = sub.add_parser("render"); p.add_argument("project"); p.add_argument("output"); p.add_argument("--soundfont", required=True); p.add_argument("--bpm", type=int, default=96)
    p = sub.add_parser("package"); p.add_argument("project"); p.add_argument("output")
    p = sub.add_parser("replay-package"); p.add_argument("package")
    args = parser.parse_args(argv)
    try:
        if args.command == "sample": write_project(make_sample(args.name), args.output)
        elif args.command in ('generate', 'continue_piece', 'compose', 'select', 'arrange', 'rewrite-middle'):
            def load(path):
                return json.loads(Path(path).read_text(encoding='utf-8')) if path else None
            if args.command in ('generate', 'continue_piece', 'compose'):
                options = dict(seed=args.seed, backend_name=args.backend, count=args.count,
                               width=args.width, timeout_ms=args.timeout_ms)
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
            project = read_project(args.project); dump(migration(project)["project"], args.output)
        elif args.command == "manifest":
            project = read_project(args.project); certificate = certificate_bundle(project)
            dump(package_manifest(project, {"certificate.json": json.dumps(certificate, sort_keys=True).encode()}), args.output)
        elif args.command == "render":
            from render import render
            dump(render(read_project(args.project), args.output, args.soundfont, args.bpm))
        elif args.command == "package":
            project = read_project(args.project); version = current(project)
            certificate = certificate_bundle(project)
            score_json = json.dumps(version["score"], ensure_ascii=False, indent=2).encode()
            cert_json = json.dumps(certificate, ensure_ascii=False, indent=2).encode()
            project_json = Path(args.project).read_bytes()
            files = {"project.json": project_json, "certificate.json": cert_json, "score.json": score_json,
                     'score-data.json': canonical(certificate['score_data']),
                     'certificate.lean': generate_lean_certificate(project).encode(),
                     'score.musicxml': export_version(version, 'musicxml'),
                     'score.lilypond': export_version(version, 'lilypond'),
                     'score.mid': export_version(version, 'midi')}
            manifest = package_manifest(project, files)
            files["manifest.json"] = json.dumps(manifest, ensure_ascii=False, indent=2).encode()
            target = Path(args.output); target.parent.mkdir(parents=True, exist_ok=True)
            with zipfile.ZipFile(target, "w", compression=zipfile.ZIP_DEFLATED) as archive:
                for name, data in files.items(): archive.writestr(name, data)
        elif args.command == "replay-package":
            with zipfile.ZipFile(args.package) as archive:
                files = {name: archive.read(name) for name in archive.namelist() if not name.startswith("/") and ".." not in Path(name).parts}
            dump(replay_delivery(files))
        return 0
    except (ValueError, OSError, RuntimeError, KeyError) as error:
        parser.exit(2, f"musiclib-composer: {error}\n")


if __name__ == "__main__":
    raise SystemExit(main())
