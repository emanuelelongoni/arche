// Keep the inactive passages out of browser Find while retaining the controls.
{
  const main = document.querySelector('main')
  const pages = new Map(Array.from(main.querySelectorAll('article'), page => [page.id, page]))
  const returns = document.getElementById('returns')
  const labels = {
    start: 'the choice of starts', table: 'your table attempt', projection: 'your projection argument',
    lists: 'the two lists in Proof C', basis: 'your basis argument',
    fields: 'your field notes', compare: 'your comparison',
    matrix: 'your prediction', line: 'your sign line argument'
  }
  // Keep the nested evidence controls too, before reader.js detaches spoilers.
  const aids = new Map(Array.from(pages.values(), page => [page, page.querySelectorAll('details')]))
  const trail = []

  function show(page) {
    const index = trail.findIndex(entry => entry.page === page)
    const previous = index < 0 ? null : trail.splice(index)[0]
    // A return inside a proof resumes that precise line. Even after jumping
    // over a detour, a fresh visit keeps the writing but closes the answers.
    if (!previous?.step) {
      for (const aid of aids.get(page)) aid.open = false
    }
    for (const other of pages.values()) other.remove()
    main.insertBefore(page, returns)
    returns.replaceChildren()
    for (const entry of [...trail].reverse()) {
      const link = document.createElement('a')
      link.href = '#' + entry.page.id
      link.textContent = 'Return to ' + labels[entry.step?.id || entry.page.id]
      returns.append(link)
    }
    returns.hidden = trail.length === 0
    for (const link of page.querySelectorAll('nav a')) {
      link.hidden = trail.some(entry => entry.page.id === link.hash.slice(1))
    }
    if (previous) (previous.step || page.querySelector('textarea') || page).focus()
    else if (trail.length) {
      page.focus({ preventScroll: true })
      page.scrollIntoView({ block: 'start' })
    }
  }

  main.addEventListener('click', event => {
    const link = event.target.closest('a')
    if (!link || !link.getAttribute('href').startsWith('#')) return
    const next = pages.get(link.hash.slice(1))
    if (!next) return
    event.preventDefault()
    const page = main.querySelector('article')
    const step = link.closest('details') ? link : null
    if (!trail.some(entry => entry.page === next)) trail.push({ page, step })
    show(next)
  })
  document.addEventListener('DOMContentLoaded', () => show(pages.get(location.hash.slice(1)) || pages.get('start')))
}
