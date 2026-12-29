import SwiftUI

@main
struct ArcheApp: App {
    @State private var tabs = Tabs()

    var body: some Scene {
        WindowGroup {
            Frame(tabs: tabs)
                .tint(Color("AccentColor"))
                .onOpenURL { tabs.follow($0) }
                .onContinueUserActivity(NSUserActivityTypeBrowsingWeb) { activity in
                    if let link = activity.webpageURL { tabs.follow(link) }
                }
        }
    }
}

/// The site under five tabs, as on Android: apps/android, MainActivity.kt.
struct Frame: View {
    @Bindable var tabs: Tabs

    var body: some View {
        TabView(selection: Binding(get: { tabs.chosen }, set: { tabs.choose($0) })) {
            ForEach(Place.allCases) { place in
                Tab(place.name, systemImage: place.picture, value: place) {
                    PageView(page: tabs.page(place))
                        .ignoresSafeArea(.container, edges: .bottom)
                        .background(Color(uiColor: air).ignoresSafeArea())
                }
            }
        }
        .sheet(item: $tabs.file) { Share(file: $0.address) }
    }
}

enum Place: String, CaseIterable, Identifiable {
    case today = "/", library = "/library", next = "/next", find = "/find", desk = "/desk"

    var id: String { rawValue }
    var name: LocalizedStringKey {
        switch self {
        case .today: "Today"
        case .library: "Library"
        case .next: "Next"
        case .find: "Find"
        case .desk: "Desk"
        }
    }
    var picture: String {
        switch self {
        case .today: "sun.max"
        case .library: "books.vertical"
        case .next: "arrow.triangle.turn.up.right.diamond"
        case .find: "magnifyingglass"
        case .desk: "pencil.and.scribble"
        }
    }
}

struct SavedFile: Identifiable {
    let address: URL
    var id: URL { address }
}

struct Share: UIViewControllerRepresentable {
    let file: URL
    func makeUIViewController(context: Context) -> UIActivityViewController { UIActivityViewController(activityItems: [file], applicationActivities: nil) }
    func updateUIViewController(_ controller: UIActivityViewController, context: Context) {}
}
