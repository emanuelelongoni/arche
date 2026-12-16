// Save only on request. The public page starts the same for every visitor.
if (document.getElementById('attempt')) {
  const byId = id => document.getElementById(id)
  // file: links can navigate instead of downloading. Make an offline copy
  // from just the published paragraphs, before any interaction or storage read.
  const prompt = [...document.querySelectorAll('[data-public]')].map(node => node.outerHTML).join('\n')
  function download(blob, name) {
    const link = document.createElement('a')
    link.href = URL.createObjectURL(blob)
    link.download = name
    link.click()
    setTimeout(() => URL.revokeObjectURL(link.href), 1000)
  }
  if (byId('export')) {
    const fibre = document.querySelector('main').dataset.question === 'orbit-fibre'
    const title = fibre ? 'Which inputs look alike?' : 'Who else gets there?'
    const subject = fibre ? 'Homomorphisms' : 'Orbit–stabiliser'
    const question = new Blob([`<!doctype html>
<html lang="en-GB"><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>${title} · Archē</title>
<style>body{max-width:35em;margin:3rem auto;padding:0 1rem;color:#1c302c;background:#fcfbf6;font:1.2rem/1.6 Georgia,serif}</style>
<header>Archē · ${subject} · Draft</header><main>${prompt}</main></html>`], { type: 'text/html' })
    byId('export').onclick = () => download(question, fibre ? 'fibre-question.html' : 'orbit-question.html')
    byId('export').hidden = false
  }

  const key = 'arche.' + (document.querySelector('main').dataset.question || 'orbit-stabiliser')
  const practice = typeof orbitPractice === 'undefined' ? null : orbitPractice
  const detour = document.querySelector('main').dataset.detour || 'cosets'
  const attempt = byId('attempt')
  // Capture the nested evidence and authored help before reader.js detaches
  // spoilers. Control IDs alone cannot distinguish replacement content.
  const disclosures = document.querySelectorAll('details')
  const editions = new Map()
  for (const disclosure of disclosures) {
    if (disclosure.id) editions.set(disclosure.id, disclosure.outerHTML)
  }
  function closeDisclosures() {
    for (const disclosure of disclosures) disclosure.open = false
  }
  const lamp = byId('lamp')
  const goal = byId('goal')
  const report = byId('report')
  const revision = byId('revision')
  const notice = byId('notice')
  const detourNotice = byId('detour-notice')
  const short = document.querySelector('input[value="known"]')
  const guided = document.querySelector('input[value="learn"]')
  let chosen = false
  let savedText = ''
  let seen = new Set()

  for (const link of document.querySelectorAll('a[data-switch-question]')) {
    link.addEventListener('click', event => {
      if (attempt.value !== savedText && !confirm('Leave this question without saving your latest writing?')) {
        event.preventDefault()
      }
    })
  }

  function showGoal() {
    byId('return-goal').textContent = 'On your return · ' + goal.selectedOptions[0].label
  }
  if (goal) goal.onchange = showGoal
  for (const route of [short, guided].filter(Boolean)) {
    // Clicking the already-selected route also makes an explicit choice.
    route.onclick = () => {
      chosen = true
      if (short?.checked && lamp) lamp.open = false
    }
  }

  // Keep the fact that help was opened even after the reader folds it away.
  const labels = { first: 'first hint', second: 'second hint', solution: 'solution', ...practice?.aids }
  function showHelp() {
    byId('help-seen').textContent = seen.size
      ? 'Help opened · ' + [...seen].map(id => labels[id]).join(', ')
      : ''
  }
  for (const id of Object.keys(labels)) {
    if (!editions.has(id)) continue
    // Rapid keyboard reveals can be folded and saved before a queued toggle.
    const disclosure = byId(id)
    new MutationObserver(() => {
      if (disclosure.open) {
        seen.add(id)
        showHelp()
      }
    }).observe(disclosure, { attributeFilter: ['open'] })
  }

  // Check the whole snapshot before applying even the first field. The
  // optional illustration is independent of the question and its symbols.
  const changed = 'The question has changed. Open the original version to resume. No changes were saved.'
  const aids = ['lamp', 'first', 'second']
  const goals = goal ? [...goal.options].map(option => option.value) : ['']
  function valid(record, allowedGoals) {
    return typeof record.text === 'string' && typeof record.short === 'boolean' &&
      [detour, 'question'].includes(record.stop) &&
      allowedGoals.includes(record.goal) && (!practice || practice.valid(record)) &&
      [...report.options].some(option => option.value === record.report) &&
      (record.editions === undefined || (record.editions && typeof record.editions === 'object' &&
        !Array.isArray(record.editions) && Object.values(record.editions).every(text => typeof text === 'string'))) &&
      Array.isArray(record.open) && record.open.every(id => aids.includes(id)) &&
      Array.isArray(record.seen) && record.seen.every(id => Object.hasOwn(labels, id))
  }

  const current = { key, prompt, goals }

  // A single wording retains the original bookmark format. Keep each other
  // wording intact without interpreting it through this page's controls.
  function historyHere(form = current) {
    const raw = localStorage.getItem(form.key)
    if (raw === null) return { revisions: [], others: [] }
    const saved = JSON.parse(raw)
    const versions = saved.version === 1 ? [saved] : saved.version === 2 && saved.versions
    if (!Array.isArray(versions) ||
        versions.some(v => v.version !== 1 || typeof v.prompt !== 'string' || !Array.isArray(v.revisions)) ||
        new Set(versions.map(v => v.prompt)).size !== versions.length) throw Error()
    const revisions = versions.find(v => v.prompt === form.prompt)?.revisions ?? []
    if (!revisions.every(item => valid(item, form.goals))) throw Error()
    return { revisions, others: versions.filter(v => v.prompt !== form.prompt) }
  }

  function storeHistory(form, { revisions, others }) {
    const versions = [...others]
    if (revisions.length) versions.push({ version: 1, prompt: form.prompt, revisions })
    if (!versions.length) localStorage.removeItem(form.key)
    else localStorage.setItem(form.key, JSON.stringify(versions.length === 1
      ? versions[0] : { version: 2, versions }))
  }

  function discardOthers(form, others) {
    const latest = historyHere(form)
    if (JSON.stringify(latest.others) !== JSON.stringify(others)) return false
    storeHistory(form, { revisions: latest.revisions, others: [] })
    return true
  }

  if (practice) practice.init(historyHere, labels, download, discardOthers)
  else {
    // Standalone bookmarks have no comparison panel.
    const copy = document.createElement('button')
    const remove = document.createElement('button')
    copy.textContent = 'Download other versions'
    remove.textContent = 'Discard other versions'
    byId('bookmark').append(copy, remove)
    copy.onclick = () => {
      if (!confirm('Download saved attempts for other wordings? This private file contains your writing.')) return
      try {
        const { others } = historyHere()
        if (!others.length) notice.textContent = 'No other versions saved.'
        else download(new Blob([JSON.stringify(others, null, 2)], { type: 'application/json' }),
          'private-bookmarks.json')
      } catch {
        notice.textContent = 'Could not download saved attempts.'
      }
    }
    remove.onclick = () => {
      try {
        const { others } = historyHere()
        if (!others.length) notice.textContent = 'No other versions saved.'
        else if (confirm('Discard all saved attempts for other wordings? Keep this edition.')) {
          notice.textContent = discardOthers(current, others)
            ? 'Other versions discarded.' : 'History changed. Try again.'
        }
      } catch {
        notice.textContent = 'Could not discard the other versions.'
      }
    }
  }

  function listRevisions(count) {
    revision.replaceChildren()
    for (let i = count; i > 0; i--) revision.add(new Option('Revision ' + i, String(i)))
    byId('history').hidden = count < 2
  }

  const folds = aids.filter(byId)
  function save(stop, exposure = false) {
    const status = stop === detour ? detourNotice : notice
    if (exposure && attempt.value.trim()) {
      status.textContent = 'Save your writing with Save attempt, or clear the box to save just the visit.'
      return
    }
    if (!exposure && !attempt.value.trim()) {
      status.textContent = 'Write an idea or question in your attempt before saving.'
      return
    }
    practice?.close()
    try {
      const { revisions, others } = historyHere()
      const open = folds.filter(id => byId(id).open)
      const used = new Set([...open, ...seen])
      revisions.push({
        stop, short: short?.checked ?? false, text: exposure ? '' : attempt.value,
        goal: goal?.value ?? '', report: exposure ? '' : report.value,
        reflection: practice?.capture(exposure),
        // A keyboard save can precede the queued toggle event.
        open, seen: [...used].filter(id => Object.hasOwn(labels, id)),
        editions: Object.fromEntries([...used].map(id => [id, editions.get(id)]))
      })
      storeHistory(current, { revisions, others })
      savedText = attempt.value
      listRevisions(revisions.length)
      status.textContent = (exposure ? 'Exposure only · Revision ' : 'Revision ') + revisions.length + ' saved in this browser.'
    } catch {
      status.textContent = 'Could not save this revision. Keep this page open.'
    }
  }

  byId('save').onclick = () => save('question')
  if (practice) byId('exposure').onclick = () => save('question', true)
  if (byId('save-detour')) byId('save-detour').onclick = () => save(detour)
  byId('resume').onclick = () => {
    practice?.close()
    try {
      const { revisions, others } = historyHere()
      if (!revisions.length && others.length) {
        notice.textContent = changed
        return
      }
      const number = Number(revision.value) || revisions.length
      const record = revisions[number - 1]
      if (!record) {
        notice.textContent = 'No saved attempt here.'
        return
      }
      if (attempt.value !== savedText && !confirm('Replace your unsaved writing with the saved attempt?')) return
      // An explicit choice on this visit takes precedence over a bookmark.
      if (short && guided && !chosen) (record.short ? short : guided).checked = true
      if (goal) {
        goal.value = record.goal
        showGoal()
      }
      report.value = record.report
      practice?.restore(record)
      savedText = attempt.value = record.text
      // A revision without edition information can still restore the writing.
      const unchanged = id => editions.has(id) && record.editions?.[id] === editions.get(id)
      const sameHelp = [...record.seen, ...record.open].every(unchanged)
      seen = new Set(record.seen.filter(unchanged))
      showHelp()
      closeDisclosures()
      for (const id of folds) byId(id).open = record.open.includes(id) && unchanged(id)
      if (short?.checked && lamp) lamp.open = false
      listRevisions(revisions.length)
      revision.value = String(number)
      notice.textContent = 'Resumed revision ' + number + '.' +
        (record.reflection?.exposure ? ' Exposure only.' : '') +
        (sameHelp ? '' : ' Some help has changed or is unavailable. Only unchanged help was restored.')
      byId(record.stop === detour && byId(detour)?.getClientRects().length ? detour : 'question').focus()
    } catch {
      notice.textContent = 'Could not resume. Your work remains on this page.'
    }
  }
  byId('discard').onclick = () => {
    let warning = 'Clear this page and erase all saved attempts for this question in this browser?'
    try {
      if (historyHere().others.length) warning = 'Clear this page and discard saves for this wording? Other versions will be kept.'
    } catch {
      warning = 'Saved history could not be read. Clear this page and leave saved history untouched?'
    }
    if (!confirm(warning)) return
    // Clearing the open page must work even after storage permission changes.
    savedText = attempt.value = ''
    report.selectedIndex = 0
    practice?.restore()
    if (detourNotice) detourNotice.textContent = ''
    if (goal) {
      goal.selectedIndex = 0
      byId('return-goal').textContent = ''
      chosen = false
      guided.checked = true
    }
    seen.clear()
    showHelp()
    closeDisclosures()
    listRevisions(0)
    try {
      const { others } = historyHere()
      storeHistory(current, { revisions: [], others })
      notice.textContent = others.length
        ? 'This wording discarded. Saved attempts for other versions were kept.'
        : 'All attempts for this question discarded.'
    } catch {
      notice.textContent = 'Page cleared. Could not erase saved attempts in this browser.'
    }
  }
  byId('bookmark').hidden = false
  if (byId('pause')) byId('pause').hidden = false
}
