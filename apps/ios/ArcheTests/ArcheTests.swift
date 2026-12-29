import XCTest

/// Against the live site. `testKept` runs after `testTabs`, once the site can no longer be reached: .github/workflows/app-apple.yml.
@MainActor
final class ArcheTests: XCTestCase {
    private let app = XCUIApplication()

    private func picture(_ name: String) {
        let shot = XCTAttachment(screenshot: app.screenshot())
        shot.name = name
        shot.lifetime = .keepAlways
        add(shot)
    }

    private func tab(_ name: String) {
        // At the foot on an iPhone, at the top on an iPad.
        let button = app.buttons[name].firstMatch
        XCTAssertTrue(button.waitForExistence(timeout: 20), name)
        button.tap()
    }

    func testTabs() throws {
        app.launch()
        XCTAssertTrue(app.webViews.firstMatch.links.firstMatch.waitForExistence(timeout: 60))
        sleep(4)
        picture("1-today")
        for (n, name) in ["Library", "Next", "Find"].enumerated() {
            tab(name)
            sleep(6)
            picture("\(n + 2)-\(name.lowercased())")
        }
        // The desk is kept from the start (FIRST in web/public/sw.js), once the service worker has begun.
        tab("Desk")
        sleep(25)
        picture("5-desk")
    }

    func testKept() throws {
        app.launch()
        tab("Desk")
        XCTAssertTrue(app.webViews.staticTexts["A copy of your work"].firstMatch.waitForExistence(timeout: 40), "the desk opens without the site")
        picture("6-desk-without-connection")
    }
}
