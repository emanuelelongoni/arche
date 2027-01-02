import SwiftUI
import WebKit

/// Where the site is. ARCHE_SITE in the environment shows another one, for tests.
let site: URL = {
    #if DEBUG
    if let other = ProcessInfo.processInfo.environment["ARCHE_SITE"], let url = URL(string: other) { return url }
    #endif
    return URL(string: "https://www.arche.academy")!
}()

/// --air in design/tokens.css, the ground of every page.
let air = UIColor(red: 0.980, green: 0.988, blue: 0.969, alpha: 1)

func isOurs(_ url: URL) -> Bool { url.scheme == site.scheme && url.host() == site.host() && url.port == site.port }

@MainActor @Observable
final class Tabs {
    private(set) var chosen = Place.today
    var file: SavedFile?
    @ObservationIgnored private var pages: [Place: Page] = [:]

    /// Each tab has a web view of its own, made when it is first shown, so that each keeps its place.
    func page(_ place: Place) -> Page {
        if let page = pages[place] { return page }
        let page = Page(home: site.appending(path: place.rawValue)) { [weak self] in self?.file = SavedFile(address: $0) }
        pages[place] = page
        return page
    }

    /// A second touch leads back to where the tab begins.
    func choose(_ place: Place) {
        if place == chosen { page(place).goHome() }
        chosen = place
    }

    /// A link to the site from elsewhere opens in the library's tab, so that nothing one is reading is lost.
    func follow(_ link: URL) {
        guard isOurs(link) else { return }
        chosen = .library
        page(.library).open(link)
    }
}

struct PageView: UIViewRepresentable {
    let page: Page
    func makeUIView(context: Context) -> WKWebView { page.start(); return page.view }
    func updateUIView(_ view: WKWebView, context: Context) {}
}

@MainActor
final class Page: NSObject, WKNavigationDelegate, WKUIDelegate, WKScriptMessageHandler {
    let view: WKWebView
    private let home: URL
    private let save: (URL) -> Void

    init(home: URL, save: @escaping (URL) -> Void) {
        self.home = home
        self.save = save
        let set = WKWebViewConfiguration()
        // Only a web view bound to the site's domain (WKAppBoundDomains in Info.plist) may have the service worker that keeps pages.
        set.limitsNavigationsToAppBoundDomains = site.scheme == "https"
        set.applicationNameForUserAgent = "Version/26.0 Safari/605.1.15 ArcheApp/\(Bundle.main.infoDictionary?["CFBundleShortVersionString"] as? String ?? "0")"
        set.allowsInlineMediaPlayback = true
        if let script = Bundle.main.url(forResource: "in-app", withExtension: "js"), let text = try? String(contentsOf: script, encoding: .utf8) {
            set.userContentController.addUserScript(WKUserScript(source: text, injectionTime: .atDocumentStart, forMainFrameOnly: true))
        }
        view = WKWebView(frame: .zero, configuration: set)
        super.init()
        set.userContentController.add(Weak(self), name: "archeApp")
        view.navigationDelegate = self
        view.uiDelegate = self
        view.allowsBackForwardNavigationGestures = true
        view.isOpaque = false
        view.backgroundColor = air
        #if DEBUG
        view.isInspectable = true
        #endif
    }

    func start() { if view.url == nil { goHome() } }
    func goHome() { open(home) }
    func open(_ url: URL) { view.load(URLRequest(url: url)) }

    // MARK: What the page sends (apps/shared/in-app.js)

    func userContentController(_ controller: WKUserContentController, didReceive message: WKScriptMessage) {
        guard message.frameInfo.isMainFrame, let from = message.frameInfo.request.url, isOurs(from),
              let text = message.body as? String,
              let said = try? JSONSerialization.jsonObject(with: Data(text.utf8)) as? [String: String],
              let name = said["save"], let data = said["data"].flatMap({ Data(base64Encoded: $0) }) else { return }
        // Only the last part of a name, so that it cannot lead out of the folder.
        let place = FileManager.default.temporaryDirectory.appending(path: (name as NSString).lastPathComponent)
        if (try? data.write(to: place)) != nil { save(place) }
    }

    // MARK: Where links lead

    func webView(_ view: WKWebView, decidePolicyFor action: WKNavigationAction) async -> WKNavigationActionPolicy {
        guard let url = action.request.url, action.targetFrame?.isMainFrame ?? true else { return .allow }
        if isOurs(url) || url.scheme == "about" { return .allow }
        // Everything else belongs to the browser, or to the app for it.
        if ["https", "http", "mailto"].contains(url.scheme) { await UIApplication.shared.open(url) }
        return .cancel
    }

    func webView(_ view: WKWebView, createWebViewWith set: WKWebViewConfiguration, for action: WKNavigationAction, windowFeatures: WKWindowFeatures) -> WKWebView? {
        if let url = action.request.url {
            if isOurs(url) { open(url) } else { UIApplication.shared.open(url) }
        }
        return nil
    }

    /// The site shows its kept pages by itself (web/public/sw.js). This is for the time before it was ever opened.
    func webView(_ view: WKWebView, didFailProvisionalNavigation navigation: WKNavigation!, withError error: Error) {
        let fault = error as NSError
        // Given up for another page, or handed to the browser.
        if fault.code == NSURLErrorCancelled || fault.domain == "WebKitErrorDomain" { return }
        let wanted = (fault.userInfo[NSURLErrorFailingURLErrorKey] as? URL) ?? home
        guard let file = Bundle.main.url(forResource: "no-connection", withExtension: "html"), let text = try? String(contentsOf: file, encoding: .utf8) else { return }
        let again = wanted.absoluteString.replacing("&", with: "&amp;").replacing("\"", with: "&quot;")
        view.loadHTMLString(text.replacing("href=\"#\"", with: "href=\"\(again)\""), baseURL: nil)
    }

    func webViewWebContentProcessDidTerminate(_ view: WKWebView) { view.reload() }

    // MARK: Questions of the page

    func webView(_ view: WKWebView, runJavaScriptConfirmPanelWithMessage message: String, initiatedByFrame frame: WKFrameInfo) async -> Bool {
        guard let top = view.window?.rootViewController else { return false }
        return await withCheckedContinuation { answer in
            let box = UIAlertController(title: nil, message: message, preferredStyle: .alert)
            box.addAction(UIAlertAction(title: String(localized: "Cancel"), style: .cancel) { _ in answer.resume(returning: false) })
            box.addAction(UIAlertAction(title: String(localized: "OK"), style: .default) { _ in answer.resume(returning: true) })
            top.present(box, animated: true)
        }
    }
}

/// The content controller would otherwise keep the page alive for good.
private final class Weak: NSObject, WKScriptMessageHandler {
    weak var page: Page?
    init(_ page: Page) { self.page = page }
    func userContentController(_ controller: WKUserContentController, didReceive message: WKScriptMessage) { page?.userContentController(controller, didReceive: message) }
}
