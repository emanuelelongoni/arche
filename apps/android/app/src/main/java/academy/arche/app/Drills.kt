package academy.arche.app

import androidx.compose.animation.animateContentSize
import androidx.compose.foundation.Canvas
import androidx.compose.foundation.background
import androidx.compose.foundation.border
import androidx.compose.foundation.clickable
import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.ExperimentalLayoutApi
import androidx.compose.foundation.layout.FlowRow
import androidx.compose.foundation.layout.Row
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.heightIn
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.layout.size
import androidx.compose.foundation.layout.width
import androidx.compose.foundation.relocation.BringIntoViewRequester
import androidx.compose.foundation.relocation.bringIntoViewRequester
import androidx.compose.foundation.selection.toggleable
import androidx.compose.foundation.shape.RoundedCornerShape
import androidx.compose.foundation.text.BasicTextField
import androidx.compose.foundation.text.KeyboardOptions
import androidx.compose.material3.Text
import androidx.compose.runtime.Composable
import androidx.compose.runtime.LaunchedEffect
import androidx.compose.runtime.getValue
import androidx.compose.runtime.key
import androidx.compose.runtime.mutableIntStateOf
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.remember
import androidx.compose.runtime.saveable.rememberSaveable
import androidx.compose.runtime.setValue
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.draw.clip
import androidx.compose.ui.draw.drawBehind
import androidx.compose.ui.geometry.CornerRadius
import androidx.compose.ui.geometry.Offset
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.graphics.SolidColor
import androidx.compose.ui.graphics.compositeOver
import androidx.compose.ui.graphics.drawscope.Fill
import androidx.compose.ui.graphics.drawscope.Stroke
import androidx.compose.ui.semantics.LiveRegionMode
import androidx.compose.ui.semantics.Role
import androidx.compose.ui.semantics.contentDescription
import androidx.compose.ui.semantics.liveRegion
import androidx.compose.ui.semantics.semantics
import androidx.compose.ui.semantics.stateDescription
import androidx.compose.ui.text.font.FontStyle
import androidx.compose.ui.text.input.ImeAction
import androidx.compose.ui.text.input.KeyboardType
import androidx.compose.ui.text.style.TextDecoration
import androidx.compose.ui.unit.dp

enum class Outcome(val says: String) { Right("Right."), Wrong("Not yet."), Helped("The answer.") }

/** What the reader typed as a whole number, with any sign for minus. */
fun whole(s: String): Int? = s.trim().takeIf { Regex("[-−–]?\\d{1,9}").matches(it) }?.replace(Regex("[−–]"), "-")?.toInt()

/** How an answer went. `given`: the options that were marked, or the numbers that were typed. */
fun Drill.judge(given: List<Int>): Outcome = when (form) {
    "numbers", "fault", "yesno" -> if (form == "yesno" && given == listOf(2)) Outcome.Helped else if (given == answer) Outcome.Right else Outcome.Wrong
    "choice" -> if (given.toSet() == answer.toSet()) Outcome.Right else Outcome.Wrong
    else -> error("A question of the form $form is new to this app")
}

@Composable
fun Button(name: String, enabled: Boolean = true, press: () -> Unit) = Box(
    Modifier.clip(RoundedCornerShape(50)).background(if (enabled) Ink.canopy else Ink.air3).clickable(enabled, role = Role.Button, onClick = press).heightIn(min = 44.dp).padding(horizontal = 21.dp),
    contentAlignment = Alignment.Center,
) { Text(name, style = LocalFaces.current.body(16f, 22f, if (enabled) Ink.air else Ink.ink4)) }

@Composable
private fun Quiet(name: String, press: () -> Unit) = Box(Modifier.clickable(role = Role.Button, onClick = press).heightIn(min = 44.dp).padding(horizontal = 2.dp), contentAlignment = Alignment.Center) {
    Text(name, style = LocalFaces.current.body(16.5f, 22f, Ink.ink3).copy(textDecoration = TextDecoration.Underline))
}

/** One question at a time, the next one behind it. A finished pile closes to a line. */
@Composable
fun Pile(b: Block.Drills, set: Setting) {
    val store = LocalStore.current
    val faces = LocalFaces.current
    val results = store["pile ${b.id}"].split(' ').filter { it.isNotEmpty() }.map { Outcome.valueOf(it) }
    var at by rememberSaveable(b.id) { mutableIntStateOf(if (results.size >= b.show) -1 else results.size) }
    var again by rememberSaveable(b.id) { mutableStateOf(false) }
    var done by rememberSaveable(b.id) { mutableStateOf(false) }
    val finished = if (again) at + 1 >= b.items.size else results.size >= b.show
    val last = at < 0 || (if (again) at + 1 >= b.items.size else results.size >= b.show - if (done) 0 else 1)

    val header: @Composable (Modifier) -> Unit = { m ->
        Row(m, verticalAlignment = Alignment.CenterVertically) {
            Words(b.title, faces.body(16f, 22f, Ink.ink3), Modifier.weight(1f))
            Row(
                Modifier.semantics { contentDescription = "${results.size} of ${b.show} done, ${results.count { it == Outcome.Right }} without help" },
                horizontalArrangement = Arrangement.spacedBy(5.dp),
            ) {
                repeat(b.show) { i ->
                    Canvas(Modifier.size(11.dp)) {
                        when (results.getOrNull(i)) {
                            null -> {}
                            Outcome.Right -> drawCircle(Ink.canopy)
                            else -> drawArc(Ink.canopy, 90f, 180f, true, style = Fill)
                        }
                        drawCircle(Ink.canopy, size.width / 2 - .7.dp.toPx(), style = Stroke(1.4.dp.toPx()))
                    }
                }
            }
        }
    }
    if (at < 0) return Row(
        Modifier.fillMaxWidth().border(1.dp, Ink.rule, RoundedCornerShape(12.dp)).padding(horizontal = 18.dp, vertical = 5.dp),
        verticalAlignment = Alignment.CenterVertically, horizontalArrangement = Arrangement.spacedBy(18.dp),
    ) {
        header(Modifier.weight(1f))
        Quiet("Look again") { again = true; done = false; at = 0 }
    }
    Column(
        Modifier.fillMaxWidth().padding(end = 9.dp, bottom = 10.dp).drawBehind {
            for (k in if (last) 0..0 else 2 downTo 0) {
                val by = Offset(k * 4.5.dp.toPx(), k * 5.dp.toPx())
                drawRoundRect(Ink.air2, by, cornerRadius = CornerRadius(12.dp.toPx()))
                drawRoundRect(Ink.rule.compositeOver(Ink.air2), by, cornerRadius = CornerRadius(12.dp.toPx()), style = Stroke(1.dp.toPx()))
            }
        }.padding(horizontal = if (set.wide) 22.dp else 16.dp, vertical = 16.dp).animateContentSize(),
    ) {
        header(Modifier.fillMaxWidth().padding(bottom = 12.dp))
        key(at, again) {
            Question(b.items[at % b.items.size], set) {
                done = true
                if (!again) store["pile ${b.id}"] = (results + it).joinToString(" ") { r -> r.name }
            }
        }
        if (done) Row(Modifier.fillMaxWidth().padding(top = 14.dp), horizontalArrangement = Arrangement.End) {
            if (finished) Button("Close") { done = false; at = -1 } else Button("Next") { done = false; at++ }
        }
    }
}

@OptIn(ExperimentalLayoutApi::class)
@Composable
private fun Question(d: Drill, set: Setting, answered: (Outcome) -> Unit) {
    val faces = LocalFaces.current
    val picked = remember { mutableStateOf(emptyList<Int>()) }
    val typed = remember { mutableStateOf(d.rows.map { "" }) }
    var result by remember { mutableStateOf<Outcome?>(null) }
    var remark by remember { mutableStateOf(emptyList<Run>()) }
    val over = result != null
    fun plain(s: String) = listOf(Run(s, -1, false, false, false, false, null, false, false))
    fun finish(r: Outcome, more: List<Run> = emptyList()) {
        if (over) return
        result = r
        remark = more
        answered(r)
    }
    fun mark(i: Int): Color? = if (!over) null else if (i in d.answer) Ink.canopy else if (i in picked.value) Ink.miss else null

    Blocks(d.question, set)
    if (d.many) Text("Mark all that apply.", style = faces.body(16f, 22f, Ink.ink3).copy(fontStyle = FontStyle.Italic), modifier = Modifier.padding(top = 8.dp))
    if (d.form == "yesno") Row(Modifier.padding(top = 14.dp), horizontalArrangement = Arrangement.spacedBy(8.dp)) {
        val names = listOf("Yes", "No", "Not sure")
        names.forEachIndexed { i, name ->
            Option(i in picked.value, over, if (i == 2) null else mark(i), Modifier, { picked.value = listOf(i); finish(d.judge(listOf(i)), if (i == 2) plain("${names[d.answer[0]]}.") else emptyList()) }) {
                Text(name, style = set.words.copy(lineHeight = set.words.fontSize * 1.4f))
            }
        }
    }
    if (d.options.isNotEmpty()) FlowRow(Modifier.padding(top = 14.dp), maxItemsInEachRow = if (d.brief) 2 else 1, horizontalArrangement = Arrangement.spacedBy(7.dp), verticalArrangement = Arrangement.spacedBy(7.dp)) {
        d.options.forEachIndexed { i, o ->
            Row(Modifier.weight(1f), verticalAlignment = Alignment.CenterVertically) {
                if (d.form == "fault") Text("${i + 1}.", style = set.words.copy(color = Ink.ink3), modifier = Modifier.width(24.dp))
                Option(i in picked.value, over, mark(i), Modifier.weight(1f), { picked.value = if (!d.many) listOf(i) else if (i in picked.value) picked.value - i else picked.value + i }) {
                    Words(o, set.words.copy(lineHeight = set.words.fontSize * 1.4f))
                }
            }
        }
        if (d.brief && d.options.size % 2 == 1) Box(Modifier.weight(1f))
    }
    d.rows.forEachIndexed { i, row ->
        val value = typed.value[i]
        val right = whole(value) == d.answer[i]
        Row(Modifier.padding(top = 12.dp), verticalAlignment = Alignment.CenterVertically, horizontalArrangement = Arrangement.spacedBy(14.dp)) {
            Words(row, set.words, Modifier.weight(1f))
            if (over && !right) Text("${d.answer[i]}".replace('-', '−'), style = set.words.copy(color = Ink.canopyDeep))
            BasicTextField(
                value, { typed.value = typed.value.toMutableList().apply { this[i] = it } }, readOnly = over, singleLine = true, textStyle = set.words.copy(color = if (over && !right) Ink.miss else Ink.ink),
                cursorBrush = SolidColor(Ink.canopy),
                // The keyboard for numbers has no minus on some telephones.
                keyboardOptions = KeyboardOptions(keyboardType = if (d.answer[i] < 0) KeyboardType.Text else KeyboardType.Number, imeAction = if (i < d.rows.lastIndex) ImeAction.Next else ImeAction.Done),
                modifier = Modifier.width(92.dp).semantics { contentDescription = "Your number ${i + 1}" },
                decorationBox = { field ->
                    Box(Modifier.background(Ink.air, RoundedCornerShape(8.dp)).border(if (over) 1.5.dp else 1.dp, if (!over) Ink.rule else if (right) Ink.canopy else Ink.miss, RoundedCornerShape(8.dp)).heightIn(min = 44.dp).padding(horizontal = 12.dp), contentAlignment = Alignment.CenterStart) { field() }
                },
            )
        }
    }
    if (!over && d.form != "yesno") Row(Modifier.padding(top = 16.dp), verticalAlignment = Alignment.CenterVertically, horizontalArrangement = Arrangement.spacedBy(18.dp)) {
        val numbers = typed.value.map(::whole)
        val given = if (d.form == "numbers") numbers.filterNotNull() else picked.value
        Button("Check", if (d.form == "numbers") null !in numbers else given.isNotEmpty()) {
            val r = d.judge(given)
            finish(r, when {
                r == Outcome.Right || d.form == "numbers" || d.many -> emptyList()
                d.form == "fault" -> plain(if (given[0] < d.answer[0]) "That line is sound." else "That line follows from the ones before it. The fault is earlier.")
                else -> d.notes.getOrNull(given[0]).orEmpty()
            })
        }
        Quiet("Show me") { finish(Outcome.Helped) }
    }
    result?.let { r ->
        // The answer may open below the edge of the screen.
        val seen = remember { BringIntoViewRequester() }
        LaunchedEffect(Unit) { seen.bringIntoView() }
        Column(Modifier.bringIntoViewRequester(seen).semantics { liveRegion = LiveRegionMode.Polite }.padding(top = 16.dp).drawBehind { drawLine(Ink.rule, Offset.Zero, Offset(size.width, 0f), 1.dp.toPx()) }.padding(top = 14.dp)) {
            val color = when (r) { Outcome.Right -> Ink.canopyDeep; Outcome.Wrong -> Ink.miss; Outcome.Helped -> Ink.ink3 }
            Row(Modifier.padding(bottom = 10.dp), verticalAlignment = Alignment.CenterVertically, horizontalArrangement = Arrangement.spacedBy(9.dp)) {
                Text(r.says, style = faces.body(14.5f, 20f, color), modifier = Modifier.background(if (r == Outcome.Wrong) Ink.miss.copy(alpha = .1f) else Ink.canopyTint, RoundedCornerShape(50)).padding(horizontal = 11.dp, vertical = 3.dp))
                if (remark.isNotEmpty()) Words(remark, set.words.copy(fontSize = set.words.fontSize * .93f))
            }
            Blocks(d.explanation, Setting(set.words.copy(fontSize = set.words.fontSize * .93f, lineHeight = set.words.lineHeight * .93f), 12.dp))
        }
    }
}

@Composable
private fun Option(on: Boolean, over: Boolean, mark: Color?, modifier: Modifier, press: () -> Unit, inside: @Composable () -> Unit) = Box(
    modifier.clip(RoundedCornerShape(8.dp)).background(if (mark == Ink.miss) Ink.miss.copy(alpha = .07f).compositeOver(Ink.air) else if (on) Ink.canopyTint else Ink.air)
        .border(if (mark == null) 1.dp else 1.6.dp, mark ?: if (on) Ink.canopy else Ink.rule, RoundedCornerShape(8.dp))
        .toggleable(on, !over, Role.Checkbox) { press() }.semantics { if (mark != null) stateDescription = if (mark == Ink.canopy) "right" else "wrong" }
        .heightIn(min = 46.dp).padding(horizontal = 14.dp, vertical = 8.dp),
    contentAlignment = Alignment.CenterStart,
) { inside() }
