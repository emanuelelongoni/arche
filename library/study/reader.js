// A browser's Find command can open closed details. Keep spoilers outside
// the searchable document until the reader asks. Native details still work
// when scripting is disabled.
for (const disclosure of document.querySelectorAll('details')) {
  const content = disclosure.lastElementChild
  function sync() {
    if (disclosure.open) disclosure.append(content)
    else content.remove()
  }
  disclosure.addEventListener('toggle', sync)
  sync()
}
