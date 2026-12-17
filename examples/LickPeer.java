import imp.Directories;
import imp.data.ChordPart;
import imp.data.MelodyPart;
import imp.data.Note;
import imp.data.Unit;
import imp.data.advice.Advisor;
import imp.lickgen.LickGen;
import imp.util.Preferences;
import java.io.InputStream;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.StringJoiner;
import polya.Polylist;
import polya.Tokenizer;

class LickPeer extends LickGen {
    LickPeer(String grammar) {
        super(grammar, null, null);
    }

    // The desktop loader sends an unconditional status update to Notate.
    @Override public void loadGrammar(String grammar) {
        getGrammar().loadGrammar(grammar);
    }

    static void loadVocabulary(Path root) throws Exception {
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
    }

    public static void main(String[] args) throws Exception {
        Path root = Path.of(args[0]);
        loadVocabulary(root);
        String grammar = root.resolve("grammars/chord+approach.grammar").toString();
        int count = Integer.parseInt(args[1]);
        int low = Integer.parseInt(args[2]), high = Integer.parseInt(args[3]);
        Polylist rhythm = Polylist.PolylistFromString("(slope -6 6 " + args[4] + ")");
        for (int i = 5; i < args.length; i++) {
            ChordPart chords = new ChordPart();
            for (String name : args[i].split(",")) chords.addChord(name, 240);
            for (int trial = 0; trial < count; trial++) {
                LickPeer engine = new LickPeer(grammar);
                engine.fillProbs(chords, 0.7, 0.05, 0.15, 0, 0, 480);
                MelodyPart melody = engine.fillPartOfMelody(low, high, 0, 6, 120, 0.01,
                        rhythm, chords, 0, false);
                StringJoiner events = new StringJoiner(",", "sample=" + args[i] + " " + trial + " [", "]");
                for (Unit unit : melody.getUnitList()) {
                    Note note = (Note) unit;
                    events.add("[" + (note.isRest() ? "null" : note.getPitch()) + "," + note.getRhythmValue() + "]");
                }
                System.out.println(events);
            }
        }
    }
}
