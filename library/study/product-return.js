// Only the current passage belongs in Find. Keep the actual controls alive.
{
  const main = document.querySelector('main')
  const chapters = new Map(Array.from(main.querySelectorAll('article'), page => [page.id, page]))
  const returns = document.getElementById('returns')
  const trail = []
  const attempts = new Map()
  const labels = {
    start: 'the choice of starts', sets: 'the dial', point: 'the one-point question',
    groups: 'exercise 11', probe: 'the group argument', proof: 'your argument',
    mix: 'your mixed readings', 'one-probe-prediction': 'your point prediction',
    diagnosis: 'your wiring diagnosis',
    'pair-codes-prediction': 'your dial prediction', 'product-test-prediction': 'your desk prediction',
    exercise: 'your exercise 11 proof', rule: 'your source rule'
  }

  main.addEventListener('focusin', event => {
    const field = event.target
    const chapter = field.closest('article')
    if (chapter && field.matches('textarea, input[type="text"]')) {
      attempts.set(chapter, { field, summary: field.closest('details')?.querySelector('summary') })
    }
  })

  function show(page, focus = true) {
    const previous = trail.indexOf(page)
    if (previous !== -1) trail.splice(previous)
    for (const chapter of chapters.values()) chapter.remove()
    // Leaving the restricted exercise never pre-opens help on a return.
    for (const aid of chapters.get('groups').querySelectorAll('details[open]')) aid.open = false
    returns.replaceChildren()
    for (const earlier of [...trail].reverse()) {
      const field = attempts.get(earlier)?.field
      const link = document.createElement('a')
      link.href = '#' + earlier.id
      link.textContent = 'Return to ' + (labels[field?.id] || labels[earlier.id])
      returns.append(link)
    }
    returns.hidden = trail.length === 0
    for (const link of page.querySelectorAll('nav a')) {
      link.hidden = trail.includes(chapters.get(link.hash.slice(1)))
    }
    chapters.get('probe').querySelector('#from-desk').hidden = !trail.includes(chapters.get('point'))
    trail.push(page)
    main.insertBefore(page, returns)
    if (focus) {
      const attempt = attempts.get(page)
      if (attempt?.field.isConnected) attempt.field.focus()
      else if (attempt?.summary?.isConnected) attempt.summary.focus()
      else {
        page.focus({ preventScroll: true })
        page.scrollIntoView({ block: 'start' })
      }
    }
  }

  main.addEventListener('click', event => {
    const link = event.target.closest('a')
    if (!link || !link.getAttribute('href').startsWith('#')) return
    const page = chapters.get(link.hash.slice(1))
    if (page) {
      event.preventDefault()
      show(page)
    }
  })
  show(chapters.get(location.hash.slice(1)) || chapters.get('start'), false)
}
