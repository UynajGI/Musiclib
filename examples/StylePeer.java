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
import java.util.StringJoiner;
import javax.sound.midi.MidiEvent;
import javax.sound.midi.ShortMessage;
import javax.sound.midi.Track;
import polya.Polylist;
import polya.Tokenizer;

class StylePeer {
    static Style loadSwing(Path root) throws Exception {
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
        return Style.getStyle("swing");
    }

    static void attacks(StringJoiner events, Track track, String part) {
        for (int i = 0; i < track.size(); i++) {
            MidiEvent event = track.get(i);
            if (event.getMessage() instanceof ShortMessage note
                    && note.getCommand() == ShortMessage.NOTE_ON && note.getData2() > 0)
                events.add("[\"" + part + "\"," + event.getTick() + "," + note.getData1() + "]");
        }
    }

    public static void main(String[] args) throws Exception {
        Style swing = loadSwing(Path.of(args[0]));
        int count = Integer.parseInt(args[1]);
        for (int i = 0; i < count; i++) {
            ChordPart chords = new ChordPart();
            for (int j = 2; j < args.length; j++) chords.addChord(args[j], 4 * Constants.BEAT);
            MidiSequence seq = new MidiSequence(480);
            long end = swing.render(seq, 0, chords, 0, chords.size(), Transposition.none,
                    true, Constants.ENDSCORE, false);
            StringJoiner events = new StringJoiner(",", "sample=" + i + " " + end + " [", "]");
            attacks(events, seq.getBassTrack(), "bass");
            attacks(events, seq.getChordTrack(), "chords");
            for (Track track : seq.getDrumTracks()) if (track != null) attacks(events, track, "drums");
            System.out.println(events);
        }
    }
}
