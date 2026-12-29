package academy.arche.app

import org.json.JSONArray
import org.json.JSONObject
import org.junit.Assert.assertEquals
import org.junit.Test
import org.junit.runner.RunWith
import org.robolectric.RobolectricTestRunner
import org.robolectric.annotation.Config
import java.io.File

/** The app calculates and says what the site does. */
@RunWith(RobolectricTestRunner::class)
@Config(sdk = [36])
class RaceTest {
    private fun JSONArray.objects() = List(length()) { getJSONObject(it) }
    private fun near(a: Double, b: Double) = assertEquals(a, b, 1e-7)

    @Test fun `as on the site`() {
        val cases = JSONArray(File("../../shared/race.json").readText()).objects()
        for (c in cases) {
            val pace = c.getJSONArray("pace")
            val race = Race(List(pace.length()) { pace.getDouble(it) }, c.optJSONObject("rest")?.let { Race.Rest(it.getInt("at"), it.getDouble("secs")) })
            near(c.getDouble("average"), race.average)
            assertEquals(c.getString("told"), told(race.average))
            val hit = race.find(race.average)
            assertEquals(c.isNull("find"), hit == null)
            if (hit != null) {
                near(c.getDouble("find"), hit)
                assertEquals(c.getString("spot"), spot(hit))
            }
            val jumps: List<JSONObject> = c.getJSONArray("jumps").objects()
            assertEquals(jumps.size, race.jumps().size)
            for ((a, b) in jumps.zip(race.jumps())) { near(a.getDouble("x"), b.x); near(a.getDouble("v"), b.v); near(a.getDouble("after"), b.after) }
            for (k in c.getJSONArray("kilometres").objects()) {
                near(k.getDouble("takes"), race.kilometre(k.getDouble("x")))
                assertEquals(k.getString("clock"), clock(race.kilometre(k.getDouble("x"))))
            }
        }
        assertEquals(7, cases.size)
    }
}
