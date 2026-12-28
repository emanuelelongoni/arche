package academy.arche.app

import androidx.compose.foundation.background
import androidx.compose.foundation.layout.Box
import androidx.compose.foundation.layout.BoxWithConstraints
import androidx.compose.foundation.layout.Column
import androidx.compose.foundation.layout.Row
import androidx.compose.foundation.layout.Spacer
import androidx.compose.foundation.layout.WindowInsets
import androidx.compose.foundation.layout.asPaddingValues
import androidx.compose.foundation.layout.fillMaxSize
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.height
import androidx.compose.foundation.layout.heightIn
import androidx.compose.foundation.layout.imePadding
import androidx.compose.foundation.layout.navigationBars
import androidx.compose.foundation.layout.padding
import androidx.compose.foundation.layout.size
import androidx.compose.foundation.layout.statusBarsPadding
import androidx.compose.foundation.layout.widthIn
import androidx.compose.foundation.border
import androidx.compose.foundation.clickable
import androidx.compose.foundation.Image
import androidx.compose.foundation.lazy.LazyColumn
import androidx.compose.foundation.lazy.LazyListState
import androidx.compose.foundation.lazy.items
import androidx.compose.foundation.lazy.itemsIndexed
import androidx.compose.foundation.lazy.rememberLazyListState
import androidx.compose.foundation.shape.RoundedCornerShape
import androidx.compose.material3.ExperimentalMaterial3Api
import androidx.compose.material3.ModalBottomSheet
import androidx.compose.material3.Text
import androidx.compose.material3.rememberModalBottomSheetState
import androidx.compose.runtime.Composable
import androidx.compose.runtime.derivedStateOf
import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.remember
import androidx.compose.runtime.rememberCoroutineScope
import androidx.compose.runtime.setValue
import androidx.compose.ui.Alignment
import androidx.compose.ui.Modifier
import androidx.compose.ui.draw.clip
import androidx.compose.ui.draw.drawBehind
import androidx.compose.ui.geometry.Offset
import androidx.compose.ui.layout.Layout
import androidx.compose.ui.layout.layout
import androidx.compose.ui.layout.layoutId
import androidx.compose.ui.res.painterResource
import androidx.compose.ui.semantics.Role
import androidx.compose.ui.semantics.heading
import androidx.compose.ui.semantics.selected
import androidx.compose.ui.semantics.semantics
import androidx.compose.ui.text.font.FontStyle
import androidx.compose.ui.unit.Dp
import androidx.compose.ui.unit.dp
import kotlinx.coroutines.launch
import kotlin.math.max

/** Takes `by` more on both sides than it is given. */
fun Modifier.layoutWider(by: Dp) = layout { m, c ->
    val more = by.roundToPx()
    val p = m.measure(c.copy(minWidth = c.minWidth + 2 * more, maxWidth = c.maxWidth + 2 * more))
    layout(p.width - 2 * more, p.height) { p.place(-more, 0) }
}

// The text, the gap and the margin of a wide page, as on the site.
private val TEXT = 544.dp
private val GAP = 44.dp
private val ASIDE = 228.dp

/** The blocks of a reading in parts, each from one heading to the next, so that only what is near the screen has to be laid out. */
fun Reading.parts(): List<List<Block>> {
    val parts = mutableListOf(mutableListOf<Block>())
    for (b in blocks) {
        if (b is Block.Heading && b.level == 2) parts += mutableListOf<Block>()
        parts.last() += b
    }
    return parts
}

@Composable
private fun Part(blocks: List<Block>, wide: Boolean) {
    val faces = LocalFaces.current
    val set = Setting(if (wide) faces.body(19f, 30.8f) else faces.body(), if (wide) 19.dp else 18.dp, wide)
    if (!wide) return Column {
        for (b in blocks) if (b !is Block.Recall || LocalStore.current["write ${b.id}"].isNotBlank()) Box(Modifier.padding(top = above(b, set))) { Shown(b, set) }
    }
    val cues = remember(blocks) { blocks.map { Cues() } }
    Layout({
        blocks.forEachIndexed { i, b ->
            Box(Modifier.layoutId(b)) { Shown(b, set, cues[i]) }
        }
    }) { children, c ->
        val text = TEXT.roundToPx()
        val aside = ASIDE.roundToPx()
        val all = text + GAP.roundToPx() + aside
        val placed = children.mapIndexed { i, m ->
            val width = when (blocks[i]) { is Block.Note -> aside; is Block.Drawing, is Block.Proofs -> all; else -> text }
            m.measure(c.copy(minWidth = width, maxWidth = width, minHeight = 0))
        }
        val tops = IntArray(blocks.size)
        var y = 0
        var free = 0 // where the margin is free
        var waiting = emptyList<Int>() // the dotted places that no note has answered yet
        blocks.forEachIndexed { i, b ->
            if (b is Block.Note) {
                // A note stands beside the words that point at it. Without such words it stands beside what comes next.
                val at = waiting.firstOrNull() ?: (y + 28.dp.roundToPx())
                waiting = waiting.drop(1)
                tops[i] = max(at, free)
                free = tops[i] + placed[i].height + 22.dp.roundToPx()
            } else {
                val space = if (placed[i].height == 0) 0 else above(b, set).roundToPx()
                val reaches = b is Block.Drawing || b is Block.Proofs
                tops[i] = max(y + space, if (reaches) free else 0)
                y = tops[i] + placed[i].height
                if (reaches) free = y + 22.dp.roundToPx()
                if (b is Block.Text || b is Block.Points) waiting = cues[i].tops.map { it + tops[i] }
            }
        }
        layout(all, max(y, free)) { placed.forEachIndexed { i, p -> p.place(if (blocks[i] is Block.Note) text + GAP.roundToPx() else 0, tops[i]) } }
    }
}

@OptIn(ExperimentalMaterial3Api::class)
@Composable
fun Page(reading: Reading, list: LazyListState = rememberLazyListState()) {
    val faces = LocalFaces.current
    val parts = remember(reading) { reading.parts() }
    var contents by remember { mutableStateOf(false) }
    val scope = rememberCoroutineScope()
    val now by remember { derivedStateOf { list.firstVisibleItemIndex } }
    BoxWithConstraints(Modifier.fillMaxSize().background(Ink.air)) {
        val wide = maxWidth >= TEXT + GAP + ASIDE + 64.dp
        Column(Modifier.fillMaxSize().statusBarsPadding()) {
            Row(
                Modifier.fillMaxWidth().height(52.dp).drawBehind { drawLine(Ink.rule, Offset(0f, size.height), Offset(size.width, size.height), 1.dp.toPx()) }.padding(horizontal = 14.dp),
                verticalAlignment = Alignment.CenterVertically,
            ) {
                Image(painterResource(R.drawable.sign), null, Modifier.size(30.dp))
                Text("Archē", style = faces.title(25f, 32f), modifier = Modifier.padding(start = 9.dp).weight(1f))
                Text(
                    "Contents", style = faces.body(16f, 22f, Ink.ink3).copy(fontStyle = FontStyle.Italic),
                    modifier = Modifier.clip(RoundedCornerShape(50)).clickable(role = Role.Button) { contents = true }.border(1.dp, Ink.rule, RoundedCornerShape(50)).padding(horizontal = 14.dp, vertical = 7.dp),
                )
            }
            LazyColumn(
                Modifier.fillMaxSize().imePadding(), list, horizontalAlignment = Alignment.CenterHorizontally,
                contentPadding = WindowInsets.navigationBars.asPaddingValues(),
            ) {
                itemsIndexed(parts, key = { i, _ -> i }) { i, p ->
                    Column(if (wide) Modifier else Modifier.widthIn(max = TEXT + MARGIN * 2).fillMaxWidth().padding(horizontal = MARGIN)) {
                        if (i == 0) Words(reading.title, if (wide) faces.title(48f, 56f) else faces.title(31f, 38f), Modifier.padding(top = if (wide) 58.dp else 34.dp, bottom = 20.dp).semantics { heading() })
                        Part(p, wide)
                    }
                }
                item { Spacer(Modifier.height(90.dp)) }
            }
        }
        if (contents) ModalBottomSheet({ contents = false }, sheetState = rememberModalBottomSheetState(true), containerColor = Ink.air2) {
            LazyColumn(Modifier.padding(horizontal = 24.dp)) {
                itemsIndexed(reading.sections) { i, (_, name) ->
                    Box(
                        Modifier.fillMaxWidth().clickable(role = Role.Button) { contents = false; scope.launch { list.animateScrollToItem(i + 1) } }.semantics { selected = now == i + 1 }.heightIn(min = 48.dp),
                        contentAlignment = Alignment.CenterStart,
                    ) { Words(name, faces.title(20f, 26f, if (now == i + 1) Ink.canopy else Ink.ink)) }
                }
                item { Spacer(Modifier.height(24.dp)) }
            }
        }
    }
}
