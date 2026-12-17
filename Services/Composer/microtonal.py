from itertools import permutations, product


_ROOTS = (0, 1, 7, 11, 12, 18, 19, 23, 30, 31, 41, 42, 49, 53, 54, 60, 61, 65, 71)
_PROGRESSIONS = (0, 19, 23, 30, 42, 49, 53)
_CHORDS = ((0, 23, 42, 58), (42, 19, 0, 56))
_DOMAINS = ((354, 426), (342, 414), (330, 402), (288, 360))


def _voicings(root, shape):
    for pcs in permutations((pc + root) % 72 for pc in shape):
        domains = [range(lo + (pc - lo) % 72, hi + 1, 72) for pc, (lo, hi) in zip(pcs, _DOMAINS, strict=True)]
        for notes in product(*domains):
            if all(a > b for a, b in zip(notes, notes[1:])):
                yield notes


def partch_progression(*, count: int = 10, min_root_positions: int = 6, min_steps: int = 2) -> list[dict]:
    if (any(type(n) is not int for n in (count, min_root_positions, min_steps))
            or not 2 <= count <= 2 * len(_ROOTS) + 1 or not 0 <= min_root_positions <= count
            or not 0 <= min_steps < count):
        raise ValueError('invalid progression size or constraints')
    choices = {(root, index): sorted(_voicings(root, shape), key=lambda p: p[-1] % 72 != root)
               for root in _ROOTS for index, shape in enumerate(_CHORDS, 1)}
    path: list[tuple[int, int, tuple[int, ...]]] = []
    used = set()

    def search(positions, steps):
        left = count - len(path)
        if positions + left < min_root_positions or min(steps) + left < min_steps:
            return False
        if left == 0:
            return True
        first = not path
        last = left == 1
        roots = (0,) if first or last else ((path[-1][0] + d) % 72 for d in _PROGRESSIONS)
        for root in roots:
            if last and -path[-1][0] % 72 not in _PROGRESSIONS:
                continue
            for index in ((path[0][1],) if last else (1, 2)):
                key = root, index
                if not last and key in used:
                    continue
                for pitches in choices.get(key, ()):
                    grounded = pitches[-1] % 72 == root
                    if (first or last) and not grounded:
                        continue
                    updated = steps
                    if not first:
                        motion = [abs(a - b) for a, b in zip(path[-1][2], pitches, strict=True)]
                        if max(motion) > 42 or (motion[-1] > 12 and not grounded):
                            continue
                        updated = tuple(n + (d <= 12) for n, d in zip(steps, motion[:3], strict=True))
                    path.append((root, index, pitches))
                    used.add(key)
                    if search(positions + grounded, updated):
                        return True
                    path.pop()
                    if not last:
                        used.remove(key)
        return False

    if not search(0, (0, 0, 0)):
        return []
    return [dict(root=root, index=index, pitches=list(notes), hz=[440 * 2 ** ((p - 414) / 72) for p in notes])
            for root, index, notes in path]
