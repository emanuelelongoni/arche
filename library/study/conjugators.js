// Keep both complete readings in the offline file. No history crosses the
// change of hypothesis, even if a reader returns through a different URL.
{
  const main = document.querySelector('main')
  const asked = new URLSearchParams(location.search).get('scope')
  const scope = ['one', 'every'].includes(asked) ? asked : main.dataset.default
  // An editor can also open the source directly before running the build.
  // Match each actual disclosure to its marked question before enabling saves.
  function matches(name) {
    const tasks = main.querySelectorAll('div[data-public][data-scope="' + name + '"]')
    const groups = main.querySelectorAll('div:not([data-public])[data-scope="' + name + '"]')
    if (tasks.length !== 1 || groups.length !== 1) return false
    const contents = element => [...element.childNodes].filter(node =>
      node.nodeType !== Node.TEXT_NODE || node.textContent.trim())
    const siblings = contents(tasks[0].parentNode)
    const index = siblings.indexOf(tasks[0])
    if (siblings[index - 1]?.data?.trim() !== 'reading:' + name + '-exercise' ||
        siblings[index + 1]?.data?.trim() !== '/reading:' + name + '-exercise') return false
    const controls = contents(groups[0]).map(node =>
      node.nodeType === Node.COMMENT_NODE ? node.data.trim() : node.dataset?.help)
    return controls.join(' ') ===
      `reading:${name}-hints first second /reading:${name}-hints ` +
      `reading:${name}-solution solution /reading:${name}-solution`
  }
  if (matches('one') && matches('every')) {
    main.dataset.question += '.' + scope
    for (const part of main.querySelectorAll('[data-scope]')) {
      if (part.dataset.scope !== scope) part.remove()
    }
    for (const help of main.querySelectorAll('[data-help]')) help.id = help.dataset.help
  } else {
    main.querySelector('nav').remove()
    main.querySelector('#question').closest('section').textContent =
      'This question is unavailable because its help may belong to another version. Saved attempts are unchanged.'
    main.querySelector('#finite a[href="#attempt"]').remove()
  }
}
