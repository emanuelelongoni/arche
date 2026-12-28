package academy.arche.app

import androidx.compose.foundation.Canvas
import androidx.compose.foundation.background
import androidx.compose.foundation.gestures.awaitEachGesture
import androidx.compose.foundation.gestures.awaitFirstDown
import androidx.compose.foundation.gestures.detectHorizontalDragGestures
import androidx.compose.foundation.gestures.drag
import androidx.compose.foundation.layout.Arrangement
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.BoxWithConstraints
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.ExperimentalLayoutApi
import androidx.compose.foundation.layout.FlowRow
import androidx.compose.foundation.layout.fillMaxSize
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.height
import androidx.compose.foundation.layout.heightIn
import androidx.compose.foundation.layout.offset
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.layout.size
import androidx.compose.foundation.selection.selectable
import androidx.compose.foundation.shape.RoundedCornerShape
import androidx.compose.foundation.text.InlineTextContent
import androidx.compose.foundation.text.appendInlineContent
import androidx.compose.material3.Text
import androidx.compose.runtime.Composable
import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableDoubleStateOf
import androidx.compose.runtime.remember
import androidx.compose.runtime.rememberUpdatedState
import androidx.compose.runtime.saveable.rememberSaveable
import androidx.compose.runtime.setValue
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.draw.clip
import androidx.compose.ui.draw.shadow
import androidx.compose.ui.geometry.Offset
import androidx.compose.ui.geometry.Size
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.graphics.PathEffect
import androidx.compose.ui.graphics.StrokeCap
import androidx.compose.ui.graphics.drawscope.Stroke
import androidx.compose.ui.hapticfeedback.HapticFeedbackType
import androidx.compose.ui.input.pointer.pointerInput
import androidx.compose.ui.platform.LocalDensity
import androidx.compose.ui.platform.LocalHapticFeedback
import androidx.compose.ui.semantics.LiveRegionMode
import androidx.compose.ui.semantics.ProgressBarRangeInfo
import androidx.compose.ui.semantics.Role
import androidx.compose.ui.semantics.contentDescription
import androidx.compose.ui.semantics.liveRegion
import androidx.compose.ui.semantics.progressBarRangeInfo
import androidx.compose.ui.semantics.semantics
import androidx.compose.ui.semantics.setProgress
import androidx.compose.ui.semantics.stateDescription
import androidx.compose.ui.text.Placeholder
import androidx.compose.ui.text.PlaceholderVerticalAlign
import androidx.compose.ui.text.TextStyle
import androidx.compose.ui.text.buildAnnotatedString
import androidx.compose.ui.text.drawText
import androidx.compose.ui.text.font.FontWeight
import androidx.compose.ui.text.rememberTextMeasurer
import androidx.compose.ui.text.style.TextAlign
import androidx.compose.ui.text.style.TextDecoration
import androidx.compose.ui.unit.Dp
import androidx.compose.ui.unit.IntOffset
import androidx.compose.ui.unit.dp
import androidx.compose.ui.unit.em
import androidx.compose.ui.unit.sp
import kotlin.math.abs
import kotlin.math.min
import kotlin.math.roundToInt

/** The reader's own run: the pace of each half kilometre, how many of them are run, and a rest. Both drawings of the reading share it. */
private data class Own(val pace: List<Double>, val halves: Int, val at: Int = 3, val secs: Int = 60) {
    override fun toString() = "${pace.joinToString(",") { "${it.toInt()}" }} $halves $at $secs"
}
private fun own(s: String) = s.split(' ').takeIf { it.size == 4 }?.let { (p, h, a, r) -> Own(p.split(',').map { it.toDouble() }, h.toInt(), a.toInt(), r.toInt()) }
private val GIVEN = listOf(
    "three kilometres" to Own(listOf(126.0, 114.0, 174.0, 156.0, 174.0, 156.0), 6),
    "the other day" to Own(listOf(174.0, 114.0, 174.0, 114.0, 174.0, 114.0), 5),
    "faster and faster" to Own(listOf(186.0, 174.0, 162.0, 150.0, 138.0, 126.0), 6),
)
private fun list(o: List<String>) = "${o.dropLast(1).joinToString(", ")} and ${o.last()}"

/** What the drawing says under itself, as in window.tsx on the site. */
fun saying(r: Race, start: Double): Triple<String, String, String> {
    val mean = r.average
    val hit = r.find(mean)
    val whole = List(r.long.toInt()) { r.kilometre(it.toDouble()) }
    val side = if (r.kilometre(0.0) < mean) "faster" else "slower"
    val three = "The three kilometres from marker to marker take ${list(whole.map(::clock))}."
    return Triple(
        "The kilometre that begins at ${fixed(start, 2)} takes ${clock(r.kilometre(start))}.",
        if (hit == null) "No kilometre takes the average time." else "The kilometre that begins at ${spot(hit)} takes exactly the average time.",
        when {
            hit != null && r.long == 3.0 && r.rest == null ->
                "$three ${if (whole.any { same(it, mean) }) "One of them is the average at once." else "At least one is above the average and at least one is below, and the window slides from the one to the other."}"
            hit != null && r.rest != null -> "This time a kilometre takes the average time even with the rest. Another run with a rest can miss it."
            hit != null -> "This time there is one. But for two and a half kilometres one cannot be sure of it."
            r.rest != null ->
                "$three So the account is right: there are kilometres faster and slower than the average. But the rest makes the time of the window jump, by ${r.rest.secs.toInt()} seconds, and the average is left out."
            else -> "Every kilometre is $side than the average. Two windows, side by side, leave half a kilometre over, and this one is ${if (side == "faster") "slow" else "fast"}."
        },
    )
}

/** A run and a window of one kilometre that slides along it. The first time the question is which kilometre takes the average time, the second time the same with a rest. */
@OptIn(ExperimentalLayoutApi::class)
@Composable
fun RaceDrawing(resting: Boolean, wide: Boolean) {
    val store = LocalStore.current
    val faces = LocalFaces.current
    val haptic = LocalHapticFeedback.current
    val own = own(store["run"]) ?: GIVEN[0].second
    fun set(o: Own) { store["run"] = "$o" }
    var x by rememberSaveable { mutableDoubleStateOf(0.0) }
    val n = if (resting) 6 else own.halves
    val race = Race(own.pace.take(n), if (resting && own.secs > 0) Race.Rest(own.at, own.secs.toDouble()) else null)
    val start = min(x, race.long - 1)
    val mean = race.average
    val words = if (wide) faces.body(17f, 26f) else faces.body(17.5f, 26f)

    fun slide(to: Double) {
        val new = (to * 20).roundToInt().coerceIn(0, ((race.long - 1) * 20).roundToInt()) / 20.0
        if (new == start) return
        // The hand feels it when the window reaches the average or passes it.
        val (a, b) = race.kilometre(start) - mean to race.kilometre(new) - mean
        if (abs(b) < 1e-7 || a * b < 0) haptic.performHapticFeedback(HapticFeedbackType.SegmentTick)
        x = new
    }

    if (resting) {
        val inline = mapOf(
            "secs" to scrub("${own.secs}", "120", "Length of the rest, in seconds", own.secs, 0..120 step 30, 24.dp) { set(own.copy(secs = it)) },
            "at" to scrub(fixed(own.at / 2.0, 1), "2.5", "Place of the lamp post, in half kilometres", own.at, 1..5 step 1, 26.dp) { set(own.copy(at = it)) },
        )
        Text(
            buildAnnotatedString {
                append("Your run once more, over three kilometres, now with a rest of ")
                appendInlineContent("secs", "${own.secs}")
                append(" seconds at the lamp post at ")
                appendInlineContent("at", fixed(own.at / 2.0, 1))
                append(" kilometres.")
            }, style = words, inlineContent = inline,
        )
    } else {
        Text("Make a run of your own: pull the time for each half kilometre up or down. Then slide the window of one kilometre along the way.", style = words)
        FlowRow(Modifier.padding(top = 14.dp), horizontalArrangement = Arrangement.spacedBy(8.dp), verticalArrangement = Arrangement.spacedBy(10.dp)) {
            Choose(GIVEN.map { it.first }, GIVEN.indexOfFirst { (_, g) -> g.halves == own.halves && g.pace.take(n) == race.pace }) { set(own.copy(pace = GIVEN[it].second.pace, halves = GIVEN[it].second.halves)) }
            Choose(listOf("2½ kilometres", "3 kilometres"), own.halves - 5) { set(own.copy(halves = it + 5)) }
        }
    }
    Scene(race, start, wide, Modifier.padding(top = 18.dp), ::slide, { i, s -> set(own.copy(pace = own.pace.mapIndexed { j, p -> if (i == j) ((s / 2).roundToInt() * 2.0).coerceIn(90.0, 240.0) else p })) }) { set(own.copy(at = it)) }
    val (now, big, why) = saying(race, start)
    Column(Modifier.padding(top = 12.dp).heightIn(min = if (wide) 150.dp else 220.dp).semantics { liveRegion = LiveRegionMode.Polite }) {
        Text(now, style = words)
        Text(big, style = faces.title(if (wide) 25f else 24f, 31f), modifier = Modifier.padding(vertical = 10.dp))
        Text(why, style = words)
    }
}

@Composable
private fun Scene(race: Race, start: Double, wide: Boolean, modifier: Modifier, slide: (Double) -> Unit, put: (Int, Double) -> Unit, post: (Int) -> Unit) = BoxWithConstraints(modifier.fillMaxWidth()) {
    val faces = LocalFaces.current
    val measurer = rememberTextMeasurer()
    // The measures of the drawing on the site: 960 by 420 on a wide page. A phone keeps nearly the full height, so that a finger can pull.
    val across = maxWidth.value
    val k = if (wide) across / 960 else .86f
    val left = if (wide) 70 * k else 8f
    val unit = if (wide) 272 * k else (across - 2 * left) / 3
    fun gx(km: Double) = left + (km * unit).toFloat()
    val base = 176f * k
    fun top(p: Double) = base - ((p - 60) * .62 * k).toFloat()
    val (low, high) = 240f * k to 384f * k
    val mean = race.average
    val hit = race.find(mean)
    val all = race.pieces()
    val leaps = race.jumps()
    val values = all.flatMap { listOf(it.v0, it.v1) } + mean + leaps.map { it.v }
    val (lo, hi) = values.min() - 8 to values.max() + 8
    fun gy(v: Double) = low + 130 * k - ((v - lo) / (hi - lo) * 110 * k).toFloat()
    // The marks at a jump never touch each other: together they are at most as high as the jump.
    val mark = min(5.6f, leaps.minOfOrNull { abs(gy(it.v) - gy(it.after)) / 2 } ?: 5.6f)
    val small = faces.body(if (wide) 14f else 13f, 17f)

    Box(Modifier.fillMaxWidth().height((424 * k).dp).semantics { contentDescription = "The time of each half kilometre: ${race.pace.joinToString(", ") { clock(it) }}" }) {
        Canvas(Modifier.fillMaxSize()) {
            fun at(x: Float, y: Float) = Offset(x.dp.toPx(), y.dp.toPx())
            fun line(color: Color, a: Offset, b: Offset, w: Float, dash: Boolean = false) = drawLine(color, a, b, w.dp.toPx(), StrokeCap.Round, if (dash) PathEffect.dashPathEffect(floatArrayOf(1.6.dp.toPx(), 4.dp.toPx())) else null)
            fun say(s: String, x: Float, baseline: Float, style: TextStyle = small, middle: Boolean = true) {
                val t = measurer.measure(s, style)
                drawText(t, topLeft = Offset(x.dp.toPx() - if (middle) t.size.width / 2f else 0f, baseline.dp.toPx() - t.firstBaseline))
            }
            drawRect(Ink.other.copy(alpha = .14f), at(gx(start), 22 * k), Size(unit.dp.toPx(), ((176 - 22) * k).dp.toPx()))
            val gap = if (wide) 5 * k else 2f
            race.pace.forEachIndexed { i, p ->
                val from = at(gx(i / 2.0) + gap, top(p))
                drawRect(Ink.moss.copy(alpha = .55f), from, Size((unit / 2 - 2 * gap).dp.toPx(), base.dp.toPx() - from.y))
                val tall = base - top(p)
                say(clock(p), gx(i / 2.0 + .25), if (tall < 34) base - tall - 15 else base - 9)
            }
            race.rest?.let {
                line(Ink.fruit, at(gx(it.at / 2.0), base), at(gx(it.at / 2.0), 40 * k), 2.4f)
                drawCircle(Ink.fruit, 6.5.dp.toPx(), at(gx(it.at / 2.0), 34 * k))
            }
            line(Ink.ink4, at(gx(0.0), base), at(gx(race.long), base), 1f)
            for (m in 0..race.long.toInt()) say("$m", gx(m.toDouble()), base + 19)
            line(Ink.ink4, at(gx(0.0), gy(mean)), at(gx(race.long - 1), gy(mean)), 1f, true)
            val goal = small.copy(fontWeight = FontWeight.SemiBold)
            val label = "average ${told(mean)}"
            val room = across - gx(race.long - 1) - 10
            if (measurer.measure(label, goal).size.width < room.dp.toPx()) say(label, gx(race.long - 1) + 10, gy(mean) + 4.5f, goal, false) else {
                say("average", gx(race.long - 1) + 10, gy(mean) - 3, goal, false)
                say(told(mean), gx(race.long - 1) + 10, gy(mean) + 13, goal, false)
            }
            if (hit != null) {
                line(Ink.fruit, at(gx(hit), gy(mean)), at(gx(hit), low + 6 * k), 1.8f)
                drawCircle(Ink.fruit, 5.8.dp.toPx(), at(gx(hit), low + 6 * k))
            }
            for (p in all) line(Ink.canopy, at(gx(p.x0), gy(p.v0)), at(gx(p.x1), gy(p.v1)), 3.2f)
            val here = at(gx(start), gy(race.kilometre(start)))
            drawCircle(Ink.field, 5.4.dp.toPx(), here)
            drawCircle(Ink.other, 5.4.dp.toPx(), here, style = Stroke(2.4.dp.toPx()))
            for (j in leaps) {
                drawCircle(Ink.field, (mark * .85f).dp.toPx(), at(gx(j.x), gy(j.after)))
                drawCircle(Ink.canopy, (mark * .85f).dp.toPx(), at(gx(j.x), gy(j.after)), style = Stroke((mark * .3f).dp.toPx()))
                drawCircle(Ink.canopy, mark.dp.toPx(), at(gx(j.x), gy(j.v)))
            }
            line(Ink.ink4, at(gx(start), base), at(gx(start), high), 1f, true)
        }
        race.pace.forEachIndexed { i, p ->
            Grip(gx(i / 2.0 + .25), top(p), Ink.canopy, true, "Half kilometre ${i + 1}", clock(p), p.toFloat(), 90f..240f, 74, { _, y -> put(i, 60 + (base - y) / (.62 * k)) }) { put(i, it.toDouble()) }
        }
        race.rest?.let { r -> Grip(gx(r.at / 2.0), 34 * k, Ink.fruit, true, "Place of the lamp post", "${fixed(r.at / 2.0, 1)} kilometres", r.at.toFloat(), 1f..5f, 3, { px, _ -> post(((px - left) / unit * 2).roundToInt().coerceIn(1, 5)) }) { post(it.roundToInt()) } }
        val end = (race.long - 1).toFloat()
        Grip(gx(start), high + 10 * k, Ink.other, false, "Where the window begins", "${fixed(start, 2)} kilometres", start.toFloat(), 0f..end, (end * 20).roundToInt() - 1, { px, _ -> slide(((px - left) / unit).toDouble()) }) { slide(it.toDouble()) }
    }
}

/**
 * A place to take hold of, in the middle of a square of 48 dp. Only there does a finger move the drawing. Everywhere else it moves the page.
 * `move` is told where the finger is, in dp from the corner of the drawing.
 */
@Composable
private fun Grip(x: Float, y: Float, color: Color, full: Boolean, name: String, says: String, now: Float, range: ClosedFloatingPointRange<Float>, steps: Int, move: (Float, Float) -> Unit, put: (Float) -> Unit) {
    val moved by rememberUpdatedState(move)
    val corner by rememberUpdatedState(Offset(x - 24, y - 24))
    Box(
        Modifier.offset { IntOffset((x - 24).dp.roundToPx(), (y - 24).dp.roundToPx()) }.size(48.dp)
            .pointerInput(Unit) {
                awaitEachGesture {
                    val down = awaitFirstDown()
                    down.consume()
                    // How far from the middle it was taken. It does not leap under the finger.
                    val off = Offset(down.position.x - size.width / 2f, down.position.y - size.height / 2f)
                    drag(down.id) {
                        it.consume()
                        moved(corner.x + (it.position.x - off.x).toDp().value, corner.y + (it.position.y - off.y).toDp().value)
                    }
                }
            }
            .semantics {
                contentDescription = name
                stateDescription = says
                progressBarRangeInfo = ProgressBarRangeInfo(now, range, steps)
                setProgress { put(it); true }
            },
    ) {
        Canvas(Modifier.fillMaxSize()) {
            if (full) drawCircle(color, 7.5.dp.toPx()) else {
                drawCircle(Ink.field, 9.dp.toPx())
                drawCircle(color, 9.dp.toPx(), style = Stroke(2.4.dp.toPx()))
            }
        }
    }
}

/** One of a few, side by side. */
@OptIn(ExperimentalLayoutApi::class)
@Composable
private fun Choose(names: List<String>, at: Int, on: (Int) -> Unit) = FlowRow(Modifier.background(Ink.canopy.copy(alpha = .09f), RoundedCornerShape(23.dp)).padding(3.dp)) {
    names.forEachIndexed { i, name ->
        Box(
            Modifier.then(if (i == at) Modifier.shadow(2.dp, RoundedCornerShape(50)).background(Ink.air2, RoundedCornerShape(50)) else Modifier).clip(RoundedCornerShape(50)).selectable(i == at, role = Role.RadioButton) { on(i) }
                .heightIn(min = 42.dp).padding(horizontal = 15.dp),
            contentAlignment = Alignment.Center,
        ) { Text(name, style = LocalFaces.current.body(16f, 22f, if (i == at) Ink.ink else Ink.ink3)) }
    }
}

/** A number in a sentence that a finger pulls to the left or to the right, a step every `each`. */
@Composable
private fun scrub(shown: String, widest: String, name: String, value: Int, steps: IntProgression, each: Dp, on: (Int) -> Unit): InlineTextContent {
    val now by rememberUpdatedState(value)
    val told by rememberUpdatedState(on)
    return InlineTextContent(Placeholder((widest.length * .5f + .6f).em, 1.35.em, PlaceholderVerticalAlign.TextCenter)) {
        Box(
            Modifier.fillMaxSize().background(Ink.canopy.copy(alpha = .12f), RoundedCornerShape(6.dp)).pointerInput(Unit) {
                var from = 0
                var way = 0f
                detectHorizontalDragGestures({ from = now; way = 0f }) { change, by ->
                    change.consume()
                    way += by
                    val to = (from + (way / each.toPx()).roundToInt() * steps.step).coerceIn(steps.first, steps.last)
                    if (to != now) told(to)
                }
            }.semantics {
                contentDescription = name
                stateDescription = shown
                progressBarRangeInfo = ProgressBarRangeInfo(value.toFloat(), steps.first.toFloat()..steps.last.toFloat(), steps.count() - 2)
                setProgress { told(steps.first + ((it - steps.first) / steps.step).roundToInt() * steps.step); true }
            },
            contentAlignment = Alignment.Center,
        ) { Text(shown, style = LocalFaces.current.body(17.5f, 22f, Ink.canopyDeep).copy(textDecoration = TextDecoration.Underline, textAlign = TextAlign.Center)) }
    }
}
