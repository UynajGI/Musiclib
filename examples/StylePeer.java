import imp.Constants;
import imp.Directories;
import imp.data.ChordPart;
import imp.data.Transposition;
import imp.data.advice.Advisor;
import imp.midi.MidiSequence;
import imp.style.Style;
import imp.util.Preferences;
import java.io.InputStream;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayDeque;
import java.util.HashMap;
import java.util.StringJoiner;
import javax.sound.midi.MidiEvent;
import javax.sound.midi.ShortMessage;
import javax.sound.midi.Track;
import polya.Polylist;
import polya.Tokenizer;

class StylePeer {
    static Style loadStyle(Path root, String file) throws Exception {
        Path vocab = Path.of(System.getProperty("user.home"), Directories.improHome, "vocab");
        Files.createDirectories(vocab);
        Files.copy(root.resolve("vocab/My.prefs"), vocab.resolve("My.prefs"));
        Preferences.loadPreferences();
        try (InputStream stream = Files.newInputStream(root.resolve("vocab/My.voc"))) {
            Tokenizer in = new Tokenizer(stream);
            Polylist rules = Polylist.nil;
            for (Object item = in.nextSexp(); item != Tokenizer.eof; item = in.nextSexp()) {
                if (!(item instanceof Polylist rule) || rule.isEmpty()) continue;
                if ("style".equals(rule.first())) Advisor.updateStyle(rule.rest());
                if ("scale".equals(rule.first()) || "chord".equals(rule.first()))
                    rules = rules.cons(rule);
            }
            new Advisor(rules.reverse());
        }
        if ("-".equals(file)) return Style.getStyle("swing");
        try (InputStream stream = Files.newInputStream(Path.of(file))) {
            Object item = new Tokenizer(stream).nextSexp();
            if (!(item instanceof Polylist rule) || !"style".equals(rule.first()))
                throw new IllegalArgumentException("style form required");
            return Style.makeStyle(rule.rest());
        }
    }

    static void notes(StringJoiner events, Track track, String part) {
        var active = new HashMap<Integer, ArrayDeque<MidiEvent>>();
        for (int i = 0; i < track.size(); i++) {
            MidiEvent event = track.get(i);
            if (!(event.getMessage() instanceof ShortMessage note)) continue;
            boolean onset = note.getCommand() == ShortMessage.NOTE_ON && note.getData2() > 0;
            boolean release = note.getCommand() == ShortMessage.NOTE_OFF
                    || note.getCommand() == ShortMessage.NOTE_ON && note.getData2() == 0;
            if (!onset && !release) continue;
            int key = note.getChannel() * 128 + note.getData1();
            var queue = active.computeIfAbsent(key, ignored -> new ArrayDeque<>());
            if (onset) {
                queue.addLast(event);
                continue;
            }
            if (queue.isEmpty()) throw new IllegalStateException("unmatched note release");
            MidiEvent start = queue.removeFirst();
            ShortMessage attack = (ShortMessage) start.getMessage();
            events.add("[\"" + part + "\"," + start.getTick() + "," + note.getData1() + ","
                    + (event.getTick() - start.getTick()) + "," + attack.getData2() + "]");
        }
        if (active.values().stream().anyMatch(queue -> !queue.isEmpty()))
            throw new IllegalStateException("missing note release");
    }

    static java.util.Random generator(Class<?> owner, String name) throws Exception {
        var field = owner.getDeclaredField(name);
        field.setAccessible(true);
        return (java.util.Random) field.get(null);
    }

    public static void main(String[] args) throws Exception {
        Style style = loadStyle(Path.of(args[0]), args[2]);
        int count = Integer.parseInt(args[1]);
        Long first = Long.getLong("musiclib.seedStart");
        java.util.Random[] generators = first == null ? null : new java.util.Random[] {
            generator(Style.class, "gen"),
            generator(imp.style.stylePatterns.BassPattern.class, "gen"),
            generator(Class.forName("java.lang.Math$RandomNumberGeneratorHolder"), "randomNumberGenerator")
        };
        for (int i = 0; i < count; i++) {
            long start = System.nanoTime();
            if (first != null) {
                var streams = new java.util.Random(first + i);
                for (var rng : generators) rng.setSeed(streams.nextLong());
            }
            ChordPart chords = new ChordPart();
            for (int j = 3; j < args.length; j++) chords.addChord(args[j], 4 * Constants.BEAT);
            MidiSequence seq = new MidiSequence(480);
            long modeled = System.nanoTime();
            long end = style.render(seq, 0, chords, 0, chords.size(), Transposition.none,
                    true, Constants.ENDSCORE, false);
            long rendered = System.nanoTime();
            StringJoiner events = new StringJoiner(",", "[", "]");
            notes(events, seq.getBassTrack(), "bass");
            notes(events, seq.getChordTrack(), "chords");
            for (Track track : seq.getDrumTracks()) if (track != null) notes(events, track, "drums");
            if (first == null) {
                System.out.println("sample=" + i + " " + end + " " + events);
                continue;
            }
            String encoded = events.toString();
            long done = System.nanoTime();
            System.out.println("timed={\"seed\":" + (first + i) + ",\"ticks\":" + end
                    + ",\"model_ns\":" + (modeled - start) + ",\"render_ns\":" + (rendered - modeled)
                    + ",\"encode_ns\":" + (done - rendered) + ",\"total_ns\":" + (done - start)
                    + ",\"events\":" + encoded + "}");
        }
    }
}
