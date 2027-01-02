package academy.arche.app

import android.content.res.AssetManager
import org.json.JSONArray
import org.json.JSONObject

// A reading as apps/format makes it. What the fields mean is in apps/format/README.md.

data class Run(
    val text: String?, val formula: Int, val italic: Boolean, val bold: Boolean, val code: Boolean, val small: Boolean,
    val link: String?, val cue: Boolean, val lead: Boolean,
)

sealed interface Item
/** One sign of a typeface, with the left end of its baseline. */
class Sign(val sign: String, val font: String, val x: Float, val y: Float, val size: Float) : Item
class Line(val x: Float, val y: Float, val width: Float, val thickness: Float) : Item
class Outline(val path: List<Any>, val x: Float, val y: Float, val filled: Boolean) : Item

/** Part of a formula that stays on one line. `ends` is its width where a line ends after it. */
class Piece(val width: Float, val ends: Float, val items: List<Item>)
/** All lengths in em. `y` is counted downwards from the top. */
class Formula(val height: Float, val depth: Float, val pieces: List<Piece>, val says: String)

class Shape(
    val path: List<Any>?, val oval: FloatArray?, val rect: FloatArray?, val text: String?, val at: FloatArray?,
    val size: Float, val align: String, val italic: Boolean, val bold: Boolean,
    val fill: String?, val stroke: String?, val width: Float, val dash: FloatArray?, val round: Boolean, val evenOdd: Boolean,
)
class Figure(val width: Float, val height: Float, val shapes: List<Shape>, val rooms: List<Room> = emptyList(), val says: String = "")
class Room(val x: Float, val y: Float, val width: Float, val tone: String, val runs: List<Run>)

sealed interface Block {
    class Text(val runs: List<Run>) : Block
    class Shown(val formula: Int) : Block
    class Heading(val level: Int, val id: String, val runs: List<Run>) : Block
    class Points(val numbered: Boolean, val items: List<List<Block>>) : Block
    class Quote(val blocks: List<Block>) : Block
    class Note(val blocks: List<Block>) : Block
    class Drawn(val figure: Figure) : Block
    class Statement(val kind: String, val isFalse: Boolean, val title: List<Run>, val blocks: List<Block>) : Block
    class Problem(val title: List<Run>, val blocks: List<Block>, val solution: List<Block>) : Block
    class Pause(val ask: List<Block>, val answer: List<Block>) : Block
    class Recall(val id: String, val blocks: List<Block>) : Block
    class Write(val id: String, val long: Boolean, val title: List<Run>, val ask: List<Block>, val hints: List<List<Block>>, val answer: List<Block>) : Block
    class Drawing(val name: String, val rest: Boolean) : Block
    class Proofs(val caption: List<Run>, val sizes: List<Figure>) : Block
    class Drills(val id: String, val title: List<Run>, val show: Int, val items: List<Drill>) : Block
}
class Drill(
    val id: String, val form: String, val many: Boolean, val brief: Boolean, val question: List<Block>, val options: List<List<Run>>,
    val notes: List<List<Run>>, val rows: List<List<Run>>, val answer: List<Int>, val explanation: List<Block>,
)

class Reading(val id: String, val title: List<Run>, val sections: List<Pair<String, List<Run>>>, val blocks: List<Block>, val formulas: List<Formula>)

private fun <T> JSONArray?.each(f: (Any) -> T): List<T> = if (this == null) emptyList() else List(length()) { f(get(it)) }
private fun Any.number() = (this as Number).toFloat()
private fun JSONObject.array(k: String) = optJSONArray(k)
private fun JSONObject.floats(k: String) = array(k)?.each { it.number() }?.toFloatArray()
private fun JSONObject.word(k: String): String? = if (isNull(k)) null else getString(k)
private fun path(a: JSONArray) = a.each { if (it is String) it else it.number() }

private fun runs(a: JSONArray?) = a.each {
    it as JSONObject
    Run(it.word("text"), it.optInt("formula", -1), it.optBoolean("italic"), it.optBoolean("bold"), it.optBoolean("code"), it.optBoolean("small"), it.word("link"), it.optBoolean("cue"), it.optBoolean("lead"))
}
private fun shape(o: JSONObject) = Shape(
    o.array("path")?.let(::path), o.floats("oval"), o.floats("rect"), o.word("text"), o.floats("at"), o.optDouble("size", 12.0).toFloat(),
    o.optString("align", "start"), o.optBoolean("italic"), o.optBoolean("bold"), o.word("fill"), o.word("stroke"), o.optDouble("width", 1.0).toFloat(),
    o.floats("dash"), o.optBoolean("round"), o.optBoolean("evenodd"),
)
private fun figure(o: JSONObject, says: String = "") = Figure(
    o.getDouble("width").toFloat(), o.getDouble("height").toFloat(), o.array("shapes").each { shape(it as JSONObject) },
    o.array("rooms").each { it as JSONObject; Room(it.getDouble("x").toFloat(), it.getDouble("y").toFloat(), it.getDouble("width").toFloat(), it.optString("tone"), runs(it.array("runs"))) }, says,
)
private fun blocks(a: JSONArray?): List<Block> = a.each { block(it as JSONObject) }
private fun block(o: JSONObject): Block = when (val type = o.getString("type")) {
    "text" -> Block.Text(runs(o.array("runs")))
    "formula" -> Block.Shown(o.getInt("formula"))
    "heading" -> Block.Heading(o.getInt("level"), o.optString("id"), runs(o.array("runs")))
    "list" -> Block.Points(o.getBoolean("numbered"), o.array("items").each { blocks(it as JSONArray) })
    "quote" -> Block.Quote(blocks(o.array("blocks")))
    "note" -> Block.Note(blocks(o.array("blocks")))
    "figure" -> Block.Drawn(figure(o))
    "statement" -> Block.Statement(o.getString("kind"), o.getBoolean("false"), runs(o.array("title")), blocks(o.array("blocks")))
    "problem" -> Block.Problem(runs(o.array("title")), blocks(o.array("blocks")), blocks(o.array("solution")))
    "pause" -> Block.Pause(blocks(o.array("ask")), blocks(o.array("answer")))
    "recall" -> Block.Recall(o.getString("id"), blocks(o.array("blocks")))
    "write" -> Block.Write(o.getString("id"), o.getString("size") != "line", runs(o.array("title")), blocks(o.array("ask")), o.array("hints").each { blocks(it as JSONArray) }, blocks(o.array("answer")))
    "drawing" -> Block.Drawing(o.getString("name"), o.getJSONObject("state").optString("show") == "rest")
    "proofs" -> Block.Proofs(runs(o.array("caption")), o.array("sizes").each { figure(it as JSONObject, o.getString("says")) })
    "drills" -> Block.Drills(o.getString("id"), runs(o.array("title")), o.getInt("show"), o.array("items").each { drill(it as JSONObject) })
    else -> error("A block of the type $type is new to this app")
}
private fun drill(o: JSONObject) = Drill(
    o.getString("id"), o.getString("form"), o.getBoolean("many"), o.getBoolean("brief"), blocks(o.array("question")), o.array("options").each { runs(it as JSONArray) },
    o.array("notes").each { runs(it as JSONArray) }, o.array("rows").each { runs(it as JSONArray) }, o.array("answer").each { (it as Number).toInt() }, blocks(o.array("explanation")),
)
private fun item(o: JSONObject): Item = o.floats("line")?.let { (x, y, w, t) -> Line(x, y, w, t) } ?: when {
    o.has("path") -> Outline(path(o.getJSONArray("path")), o.getDouble("x").toFloat(), o.getDouble("y").toFloat(), o.getBoolean("filled"))
    else -> Sign(o.getString("sign"), o.getString("font"), o.getDouble("x").toFloat(), o.getDouble("y").toFloat(), o.getDouble("size").toFloat())
}

fun reading(json: String): Reading {
    val o = JSONObject(json)
    require(o.getInt("format") == 1) { "This reading needs a newer app" }
    return Reading(
        o.getString("id"), runs(o.array("title")), o.array("sections").each { it as JSONObject; it.getString("id") to runs(it.array("runs")) }, blocks(o.array("blocks")),
        o.array("formulas").each { f ->
            f as JSONObject
            Formula(f.getDouble("height").toFloat(), f.getDouble("depth").toFloat(), f.array("pieces").each { p ->
                p as JSONObject
                val w = p.getDouble("width").toFloat()
                Piece(w, p.optDouble("ends", w.toDouble()).toFloat(), p.array("items").each { item(it as JSONObject) })
            }, f.getString("says"))
        },
    )
}
fun AssetManager.pack(name: String): Reading = reading(open("readings/$name.json").bufferedReader().readText())
