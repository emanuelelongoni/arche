package academy.arche.app

import android.content.Intent
import android.net.Uri
import android.os.Bundle
import android.util.Base64
import android.view.View
import android.view.ViewGroup.LayoutParams.MATCH_PARENT
import android.view.ViewGroup.LayoutParams.WRAP_CONTENT
import android.webkit.ValueCallback
import android.webkit.WebChromeClient
import android.webkit.WebResourceError
import android.webkit.WebResourceRequest
import android.webkit.WebView
import android.webkit.WebViewClient
import android.widget.FrameLayout
import android.widget.LinearLayout
import android.widget.Toast
import androidx.activity.ComponentActivity
import androidx.activity.OnBackPressedCallback
import androidx.activity.enableEdgeToEdge
import androidx.activity.result.contract.ActivityResultContracts
import androidx.core.view.ViewCompat
import androidx.core.view.WindowInsetsCompat
import androidx.webkit.WebViewCompat
import androidx.webkit.WebViewFeature
import com.google.android.material.bottomnavigation.BottomNavigationView
import com.google.android.material.navigation.NavigationBarView
import org.json.JSONObject

/** The site under five tabs. Each tab is a web view of its own, made when it is first opened, so that each keeps its place. */
class MainActivity : ComponentActivity() {
    private val site: Uri = Uri.parse(BuildConfig.SITE)
    private val places = linkedMapOf(R.id.today to "/", R.id.library to "/library", R.id.next to "/next", R.id.find to "/find", R.id.desk to "/desk")
    private val views = mutableMapOf<Int, WebView>()
    private lateinit var frame: FrameLayout
    private lateinit var bar: BottomNavigationView
    private val inApp by lazy { assets.open("in-app.js").bufferedReader().readText() }
    private val noConnection by lazy { assets.open("no-connection.html").bufferedReader().readText() }

    /** What waits for the reader to say where a file goes, and who waits for a file. */
    private var toSave: ByteArray? = null
    private var asked: ValueCallback<Array<Uri>>? = null
    private val save = registerForActivityResult(ActivityResultContracts.StartActivityForResult()) { result ->
        val bytes = toSave
        toSave = null
        val place = result.data?.data ?: return@registerForActivityResult
        val done = bytes != null && runCatching { contentResolver.openOutputStream(place)!!.use { it.write(bytes) } }.isSuccess
        Toast.makeText(this, if (done) "Saved" else "The file could not be saved", Toast.LENGTH_LONG).show()
    }
    private val choose = registerForActivityResult(ActivityResultContracts.StartActivityForResult()) { result ->
        asked?.onReceiveValue(WebChromeClient.FileChooserParams.parseResult(result.resultCode, result.data))
        asked = null
    }

    override fun onCreate(state: Bundle?) {
        enableEdgeToEdge()
        super.onCreate(state)
        frame = FrameLayout(this)
        bar = BottomNavigationView(this).apply {
            inflateMenu(R.menu.tabs)
            labelVisibilityMode = NavigationBarView.LABEL_VISIBILITY_LABELED
            setBackgroundColor(getColor(R.color.air_3))
            itemIconTintList = getColorStateList(R.color.tab)
            itemTextColor = getColorStateList(R.color.tab)
            itemActiveIndicatorColor = getColorStateList(R.color.canopy_tint)
            setOnItemSelectedListener { show(it.itemId); true }
            // A second touch leads back to where the tab begins.
            setOnItemReselectedListener { open(it.itemId, places.getValue(it.itemId)) }
        }
        val root = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            setBackgroundColor(getColor(R.color.air))
            addView(frame, LinearLayout.LayoutParams(MATCH_PARENT, 0, 1f))
            addView(bar, LinearLayout.LayoutParams(MATCH_PARENT, WRAP_CONTENT))
        }
        // The keyboard takes the place of the tabs, and the page keeps clear of clock and camera.
        ViewCompat.setOnApplyWindowInsetsListener(root) { _, all ->
            val bars = all.getInsets(WindowInsetsCompat.Type.systemBars() or WindowInsetsCompat.Type.displayCutout())
            val keys = all.getInsets(WindowInsetsCompat.Type.ime()).bottom
            bar.visibility = if (keys > 0) View.GONE else View.VISIBLE
            bar.setPadding(0, 0, 0, bars.bottom)
            root.setPadding(bars.left, bars.top, bars.right, keys)
            WindowInsetsCompat.CONSUMED
        }
        setContentView(root)

        onBackPressedDispatcher.addCallback(this, object : OnBackPressedCallback(true) {
            override fun handleOnBackPressed() {
                val view = views[bar.selectedItemId]
                when {
                    view?.canGoBack() == true -> view.goBack()
                    bar.selectedItemId != R.id.today -> bar.selectedItemId = R.id.today
                    else -> moveTaskToBack(true)
                }
            }
        })

        val tab = state?.getInt("tab") ?: R.id.today
        places.keys.forEach { id -> state?.getBundle("view$id")?.let { make(id).restoreState(it) } }
        bar.selectedItemId = tab
        show(tab)
        if (state == null) follow(intent)
    }

    override fun onNewIntent(intent: Intent) {
        super.onNewIntent(intent)
        follow(intent)
    }

    /** A link to the site from elsewhere opens in the library's tab, so that nothing one is reading is lost. */
    private fun follow(intent: Intent) {
        val link = intent.data?.takeIf(::isOurs) ?: return
        bar.selectedItemId = R.id.library
        open(R.id.library, link.toString().removePrefix(BuildConfig.SITE))
    }

    override fun onSaveInstanceState(out: Bundle) {
        super.onSaveInstanceState(out)
        out.putInt("tab", bar.selectedItemId)
        views.forEach { (id, view) -> out.putBundle("view$id", Bundle().also { view.saveState(it) }) }
    }

    // A page saves what was written when it hears that it is hidden.
    override fun onPause() {
        super.onPause()
        views.values.forEach { it.onPause() }
    }

    override fun onResume() {
        super.onResume()
        views[bar.selectedItemId]?.onResume()
    }

    override fun onDestroy() {
        views.values.forEach { frame.removeView(it); it.destroy() }
        super.onDestroy()
    }

    private fun isOurs(address: Uri) = address.scheme == site.scheme && address.authority == site.authority

    private fun open(id: Int, path: String) = make(id).loadUrl(BuildConfig.SITE + path)

    private fun show(id: Int) {
        val view = make(id)
        if (view.url == null) open(id, places.getValue(id))
        views.forEach { (other, v) ->
            v.visibility = if (other == id) View.VISIBLE else View.GONE
            if (other == id) v.onResume() else v.onPause()
        }
    }

    private fun make(id: Int): WebView = views.getOrPut(id) {
        WebView(this).apply {
            setBackgroundColor(getColor(R.color.air))
            visibility = View.GONE
            settings.javaScriptEnabled = true
            settings.domStorageEnabled = true
            settings.allowFileAccess = false
            settings.allowContentAccess = false
            settings.userAgentString += " ArcheApp/${BuildConfig.VERSION_NAME}"
            webViewClient = Pages()
            webChromeClient = Files()
            val origin = setOf(BuildConfig.SITE)
            // Both come with every web view of the last years; without them the pages work, but a file cannot be saved.
            if (WebViewFeature.isFeatureSupported(WebViewFeature.WEB_MESSAGE_LISTENER))
                WebViewCompat.addWebMessageListener(this, "archeApp", origin) { _, message, _, main, _ -> if (main) hear(message.data) }
            if (WebViewFeature.isFeatureSupported(WebViewFeature.DOCUMENT_START_SCRIPT))
                WebViewCompat.addDocumentStartJavaScript(this, inApp, origin)
            frame.addView(this, FrameLayout.LayoutParams(MATCH_PARENT, MATCH_PARENT))
        }
    }

    private fun hear(text: String?) {
        val said = runCatching { JSONObject(text ?: "") }.getOrNull() ?: return
        if (!said.has("save")) return
        toSave = runCatching { Base64.decode(said.getString("data"), Base64.DEFAULT) }.getOrNull() ?: return
        save.launch(
            Intent(Intent.ACTION_CREATE_DOCUMENT)
                .addCategory(Intent.CATEGORY_OPENABLE)
                .setType(said.optString("type").substringBefore(';').ifEmpty { "application/octet-stream" })
                .putExtra(Intent.EXTRA_TITLE, said.getString("save")),
        )
    }

    private inner class Pages : WebViewClient() {
        override fun shouldOverrideUrlLoading(view: WebView, request: WebResourceRequest): Boolean {
            if (!request.isForMainFrame || isOurs(request.url)) return false
            // Everything else belongs to the browser, or to the app for it.
            runCatching { startActivity(Intent(Intent.ACTION_VIEW, request.url)) }
            return true
        }

        /** The site shows its kept pages by itself (web/public/sw.js). This is for the time before it was ever opened. */
        override fun onReceivedError(view: WebView, request: WebResourceRequest, error: WebResourceError) {
            if (!request.isForMainFrame) return
            val again = request.url.toString().replace("&", "&amp;").replace("\"", "&quot;")
            view.loadDataWithBaseURL(null, noConnection.replace("href=\"#\"", "href=\"$again\""), "text/html", "utf-8", null)
        }

        override fun onRenderProcessGone(view: WebView, detail: android.webkit.RenderProcessGoneDetail): Boolean {
            // The system took the memory of a page. It is made anew when its tab is shown.
            val id = views.entries.first { it.value == view }.key
            views.remove(id)
            frame.removeView(view)
            view.destroy()
            if (id == bar.selectedItemId) show(id)
            return true
        }
    }

    private inner class Files : WebChromeClient() {
        override fun onShowFileChooser(view: WebView, callback: ValueCallback<Array<Uri>>, params: FileChooserParams): Boolean {
            asked?.onReceiveValue(null)
            asked = callback
            return runCatching { choose.launch(params.createIntent()) }.isSuccess.also { if (!it) asked = null }
        }
    }
}
