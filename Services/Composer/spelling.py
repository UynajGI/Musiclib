from Services.IO.musicxml import transpose_pitch


def enharmonic(pitch: dict, *, direction: int) -> dict:
    if type(direction) is not int or direction not in (-1, 1):
        raise ValueError('expected an adjacent letter direction of -1 or 1')
    if (not isinstance(pitch, dict) or set(pitch) != {'letter', 'alter', 'octave'}
            or pitch['letter'] not in tuple('CDEFGAB') or type(pitch['alter']) is not int
            or type(pitch['octave']) is not int or not 0 <= pitch['octave'] <= 9):
        raise ValueError('expected a spelled pitch with an integer alteration and octave 0..9')
    return transpose_pitch(pitch, direction, 0)
