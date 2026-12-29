package academy.arche.app

import androidx.compose.animation.AnimatedVisibility
import androidx.compose.animation.core.animateFloatAsState
import androidx.compose.foundation.Canvas
import androidx.compose.foundation.background
import androidx.compose.foundation.border
import androidx.compose.foundation.clickable
import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.BoxWithConstraints
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.Row
import androidx.compose.foundation.layout.aspectRatio
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.heightIn
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.layout.size
import androidx.compose.foundation.layout.width
import androidx.compose.foundation.layout.widthIn
import androidx.compose.foundation.shape.RoundedCornerShape
import androidx.compose.foundation.text.BasicTextField
import androidx.compose.foundation.text.KeyboardOptions
import androidx.compose.material3.Text
import androidx.compose.runtime.Composable
import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.saveable.rememberSaveable
import androidx.compose.runtime.setValue
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.draw.drawBehind
import androidx.compose.ui.draw.rotate
import androidx.compose.ui.geometry.Offset
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.graphics.Path
import androidx.compose.ui.graphics.SolidColor
import androidx.compose.ui.layout.Layout
import androidx.compose.ui.semantics.Role
import androidx.compose.ui.semantics.clearAndSetSemantics
import androidx.compose.ui.semantics.contentDescription
import androidx.compose.ui.semantics.heading
import androidx.compose.ui.semantics.semantics
import androidx.compose.ui.semantics.stateDescription
import androidx.compose.ui.text.TextStyle
import androidx.compose.ui.text.font.FontStyle
import androidx.compose.ui.text.font.FontWeight
import androidx.compose.ui.text.input.KeyboardCapitalization
import androidx.compose.ui.text.style.TextAlign
import androidx.compose.ui.unit.Dp
import androidx.compose.ui.unit.dp
import androidx.compose.ui.unit.sp
import kotlin.math.roundToInt

/** How a block is set: the style of its words, and the space above it. `wide`: the notes stand in the margin. */
class Setting(val words: TextStyle, val space: Dp = 18.dp, val wide: Boolean = false)

fun Modifier.leftLine(color: Color, width: Dp) = drawBehind { drawRect(color, size = size.copy(width = width.toPx())) }

@Composable
fun Blocks(blocks: List<Block>, set: Setting, modifier: Modifier = Modifier) = Column(modifier) {
    blocks.forEachIndexed { i, b -> Box(Modifier.padding(top = if (i == 0) 0.dp else above(b, set))) { Shown(b, set) } }
}

/** The space above a block that is not the first. */
fun above(b: Block, set: Setting): Dp = when (b) {
    is Block.Text, is Block.Points, is Block.Shown -> set.space
    is Block.Heading -> if (b.level == 2) 62.dp else 22.dp
    is Block.Note, is Block.Drawn -> 22.dp
    is Block.Statement, is Block.Quote, is Block.Problem, is Block.Drills -> 32.dp
    is Block.Pause, is Block.Recall, is Block.Write -> 36.dp
    is Block.Drawing, is Block.Proofs -> 44.dp
}

@Composable
fun Shown(b: Block, set: Setting, cues: Cues? = null) {
    val faces = LocalFaces.current
    val words = set.words
    when (b) {
        is Block.Text -> Words(b.runs, words, cues = cues)
        is Block.Shown -> Shown(LocalFormulas.current[b.formula], words, Modifier.padding(vertical = 4.dp))
        is Block.Heading -> Words(
            b.runs, if (b.level == 2) faces.title(28f, 34f) else words.copy(fontWeight = FontWeight.SemiBold), Modifier.semantics { heading() },
        )
        is Block.Points -> Column(verticalArrangement = Arrangement.spacedBy(10.dp)) {
            b.items.forEachIndexed { i, item ->
                Row {
                    Text(if (b.numbered) "${i + 1}." else "•", style = words.copy(color = Ink.ink3), modifier = Modifier.width(24.dp))
                    // The dotted places of a list are counted through its items by whoever sets the margin.
                    Blocks(item, set)
                }
            }
        }
        is Block.Quote -> Blocks(b.blocks, Setting(words.copy(color = Ink.ink3), set.space), Modifier.padding(horizontal = 24.dp))
        is Block.Note -> Note(b, if (set.wide) Modifier else Modifier.leftLine(Ink.mossSoft, 2.dp).padding(start = 18.dp))
        is Block.Drawn -> Shapes(b.figure, Modifier.widthIn(max = b.figure.width.dp).fillMaxWidth().aspectRatio(b.figure.width / b.figure.height))
        is Block.Statement -> Statement(b.kind, b.isFalse, b.title) { Blocks(b.blocks, set) }
        is Block.Problem -> Statement("Problem", false, b.title) {
            Blocks(b.blocks, set)
            Fold("Show a solution", Modifier.padding(top = 10.dp)) { Blocks(b.solution, set) }
        }
        is Block.Pause -> Row {
            Canvas(Modifier.padding(top = 9.dp).size(12.dp)) {
                val w = size.width
                val bud = Path().apply { moveTo(0f, 0f); lineTo(w * .4f, 0f); quadraticTo(w, 0f, w, w * .6f); lineTo(w, w); lineTo(w * .6f, w); quadraticTo(0f, w, 0f, w * .4f); close() }
                drawPath(bud, Ink.canopy, style = androidx.compose.ui.graphics.drawscope.Stroke(1.2.dp.toPx()))
            }
            Column(Modifier.padding(start = 14.dp)) {
                Blocks(b.ask, Setting(words.copy(fontStyle = FontStyle.Italic), set.space))
                Fold("When you have thought about it", Modifier.padding(top = 6.dp)) { Blocks(b.answer, Setting(words, set.space)) }
            }
        }
        is Block.Recall -> {
            val wrote = LocalStore.current["write ${b.id}"].trim()
            if (wrote.isNotEmpty()) Column {
                Blocks(b.blocks, set)
                Text(wrote, style = words.copy(color = Ink.ink3), modifier = Modifier.padding(top = 10.dp).leftLine(Ink.moss, 2.dp).padding(start = 16.dp))
            }
        }
        is Block.Write -> Column {
            if (b.title.isNotEmpty()) Words(b.title, words.copy(fontWeight = FontWeight.SemiBold), Modifier.padding(bottom = 10.dp).semantics { heading() })
            Blocks(b.ask, set)
            Fold(if (b.long) "Write your answer" else "Write your guess", Modifier.padding(top = 8.dp), LocalStore.current["write ${b.id}"].isNotBlank()) { Paper(b.id, b.long, words) }
            b.hints.forEachIndexed { i, h -> Fold(if (i == 0) "A hint" else "Another hint") { Blocks(h, set) } }
            if (b.answer.isNotEmpty()) Fold("Compare with one good answer") { Blocks(b.answer, set) }
        }
        is Block.Drawing -> {
            require(b.name == "ana-cont/window") { "The drawing ${b.name} is new to this app" }
            Plate(set) { RaceDrawing(b.rest, it) }
        }
        is Block.Proofs -> Proofs(b)
        is Block.Drills -> Pile(b, set)
    }
}

@Composable
fun Note(b: Block.Note, modifier: Modifier = Modifier) = Blocks(b.blocks, Setting(LocalFaces.current.body(16f, 23.2f, Ink.ink3), 12.dp), modifier)

@Composable
private fun Statement(kind: String, isFalse: Boolean, title: List<Run>, inside: @Composable () -> Unit) {
    val color = if (isFalse) Ink.miss else Ink.canopy
    Column(Modifier.leftLine(if (isFalse) Ink.miss else Ink.moss, 1.dp).padding(start = 18.dp)) {
        Text(kind.uppercase(), style = LocalFaces.current.body(11.5f, 16f, color).copy(letterSpacing = 1.sp))
        if (title.isNotEmpty()) Words(title, LocalFaces.current.title(21f, 27f), Modifier.padding(top = 4.dp).semantics { heading() })
        Column(Modifier.padding(top = 10.dp)) { inside() }
    }
}

/** Something that the reader opens when they want it. */
@Composable
fun Fold(name: String, modifier: Modifier = Modifier, first: Boolean = false, inside: @Composable () -> Unit) {
    var open by rememberSaveable { mutableStateOf(first) }
    val turn by animateFloatAsState(if (open) 90f else 0f, label = "turn")
    Column(modifier) {
        Row(
            Modifier.clickable(role = Role.Button) { open = !open }.heightIn(min = 44.dp).semantics { stateDescription = if (open) "open" else "closed" },
            verticalAlignment = Alignment.CenterVertically,
        ) {
            Canvas(Modifier.size(10.dp).rotate(turn)) {
                drawPath(Path().apply { moveTo(0f, 0f); lineTo(size.width, size.height / 2); lineTo(0f, size.height); close() }, Ink.moss)
            }
            Text(name, style = LocalFaces.current.body(17f, 24f, Ink.ink3).copy(fontStyle = FontStyle.Italic), modifier = Modifier.padding(start = 9.dp, end = 12.dp))
        }
        AnimatedVisibility(open) { Box(Modifier.padding(start = 2.dp, top = 4.dp, bottom = 12.dp)) { inside() } }
    }
}

@Composable
private fun Paper(id: String, long: Boolean, words: TextStyle) {
    val store = LocalStore.current
    // The field keeps its own state, so that the keyboard never waits for the store.
    var text by rememberSaveable { mutableStateOf(store["write $id"]) }
    BasicTextField(
        text, { text = it; store["write $id"] = it }, textStyle = words, cursorBrush = SolidColor(Ink.canopy),
        keyboardOptions = KeyboardOptions(capitalization = KeyboardCapitalization.Sentences),
        modifier = Modifier.fillMaxWidth().heightIn(min = if (long) 170.dp else 84.dp).background(Ink.air2, RoundedCornerShape(8.dp))
            .border(1.dp, Ink.rule, RoundedCornerShape(8.dp)).padding(14.dp).semantics { contentDescription = "Your answer" },
    )
}

/** The field that a drawing stands on. On a narrow page it goes from edge to edge. */
@Composable
private fun Plate(set: Setting, inside: @Composable (Boolean) -> Unit) {
    val corner = RoundedCornerShape(if (set.wide) 12.dp else 0.dp)
    Column(
        (if (set.wide) Modifier else Modifier.edgeToEdge(MARGIN)).fillMaxWidth().background(Ink.field, corner)
            .padding(horizontal = if (set.wide) 30.dp else MARGIN, vertical = if (set.wide) 26.dp else 22.dp),
    ) { inside(set.wide) }
}
val MARGIN = 20.dp
private fun Modifier.edgeToEdge(by: Dp) = then(
    Modifier.layoutWider(by),
)

/** The proofs of a theorem as a plan: where they start, where they differ and where they meet. */
@Composable
private fun Proofs(b: Block.Proofs) = Column {
    val faces = LocalFaces.current
    BoxWithConstraints {
        val f = b.sizes.filter { it.width <= maxWidth.value + 40 }.maxByOrNull { it.width } ?: b.sizes.minBy { it.width }
        val scale = maxWidth.value / f.width
        Box(Modifier.fillMaxWidth().aspectRatio(f.width / f.height)) {
            Shapes(f, Modifier.matchParentSize())
            Layout({
                for (r in f.rooms) Words(
                    r.runs, (if (r.tone.isEmpty()) faces.body(17f * scale.coerceAtMost(1f), 22f) else faces.title(20f, 25f)).copy(textAlign = TextAlign.Center), Modifier.clearAndSetSemantics {},
                )
            }) { children, c ->
                val k = c.maxWidth / f.width
                val rooms = f.rooms.zip(children) { r, m -> r to m.measure(c.copy(minWidth = 0, maxWidth = (r.width * k).roundToInt(), minHeight = 0)) }
                layout(c.maxWidth, c.maxHeight) { for ((r, p) in rooms) p.place((r.x * k - p.width / 2f).roundToInt(), (r.y * k - p.height / 2f).roundToInt()) }
            }
        }
    }
    Words(b.caption, faces.body(16f, 23.2f, Ink.ink3), Modifier.padding(top = 16.dp).widthIn(max = 600.dp))
}
