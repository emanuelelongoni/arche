// Save only on request. The public page starts the same for every visitor.
{
  const byId = id => document.getElementById(id)
  // file: links can navigate instead of downloading. Make an offline copy
  // from just the published paragraphs, before any interaction or storage read.
  const prompt = [...document.querySelectorAll('[data-public]')].map(node => node.outerHTML).join('\n')
  const question = new Blob([`<!doctype html>
<html lang="en-GB"><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>Who else gets there? · Archē</title>
<style>body{max-width:35em;margin:3rem auto;padding:0 1rem;color:#1c302c;background:#fcfbf6;font:1.2rem/1.6 Georgia,serif}</style>
<header>Archē · Orbit–stabiliser · Draft</header><main>${prompt}</main></html>`], { type: 'text/html' })
  byId('export').onclick = () => {
    const link = document.createElement('a')
    link.href = URL.createObjectURL(question)
    link.download = 'orbit-question.html'
    link.click()
    setTimeout(() => URL.revokeObjectURL(link.href), 1000)
  }
  byId('export').hidden = false

  const key = 'arche.orbit-stabiliser'
  const attempt = byId('attempt')
  const lamp = byId('lamp')
  const goal = byId('goal')
  const report = byId('report')
  const revision = byId('revision')
  const notice = byId('notice')
  const short = document.querySelector('input[value="known"]')
  const guided = document.querySelector('input[value="learn"]')
  let chosen = false
  let savedText = ''
  let seen = new Set()

  function showGoal() {
    byId('return-goal').textContent = 'On your return · ' + goal.selectedOptions[0].label
  }
  goal.onchange = showGoal
  for (const route of [short, guided]) {
    // Clicking the already-selected route also makes an explicit choice.
    route.onclick = () => {
      chosen = true
      if (short.checked && lamp) lamp.open = false
    }
  }

  // Keep the fact that help was opened even after the reader folds it away.
  const labels = { first: 'first hint', second: 'second hint', solution: 'solution' }
  function showHelp() {
    byId('help-seen').textContent = seen.size
      ? 'Help opened · ' + [...seen].map(id => labels[id]).join(', ')
      : ''
  }
  for (const id of Object.keys(labels)) {
    byId(id).ontoggle = () => {
      if (byId(id).open) {
        seen.add(id)
        showHelp()
      }
    }
  }

  // Check the whole snapshot before applying even the first field. The
  // optional illustration is independent of the question and its symbols.
  const changed = 'The question has changed. Open the original version to resume. No changes were saved.'
  const aids = ['lamp', 'first', 'second']
  function valid(record) {
    return typeof record.text === 'string' && typeof record.short === 'boolean' &&
      ['cosets', 'question'].includes(record.stop) &&
      [...goal.options].some(option => option.value === record.goal) &&
      [...report.options].some(option => option.value === record.report) &&
      Array.isArray(record.open) && record.open.every(id => aids.includes(id)) &&
      Array.isArray(record.seen) && record.seen.every(id => Object.hasOwn(labels, id))
  }

  function historyHere() {
    const raw = localStorage.getItem(key)
    if (raw === null) return []
    const record = JSON.parse(raw)
    if (record.version !== 1 || record.prompt !== prompt) return null
    if (!Array.isArray(record.revisions) || !record.revisions.every(valid)) throw Error()
    return record.revisions
  }

  function listRevisions(count) {
    revision.replaceChildren()
    for (let i = count; i > 0; i--) revision.add(new Option('Revision ' + i, String(i)))
    byId('history').hidden = count < 2
  }

  const folds = aids.filter(byId)
  function save(stop) {
    const status = stop === 'cosets' ? byId('detour-notice') : notice
    if (!attempt.value.trim()) {
      status.textContent = 'Write an idea or question in your attempt before saving.'
      return
    }
    try {
      const revisions = historyHere()
      if (!revisions) {
        status.textContent = changed
        return
      }
      revisions.push({
        stop, short: short.checked, text: attempt.value, goal: goal.value, report: report.value,
        open: folds.filter(id => byId(id).open), seen: [...seen]
      })
      localStorage.setItem(key, JSON.stringify({ version: 1, prompt, revisions }))
      savedText = attempt.value
      listRevisions(revisions.length)
      status.textContent = 'Revision ' + revisions.length + ' saved in this browser.'
    } catch {
      status.textContent = 'Could not save this revision. Keep this page open.'
    }
  }

  byId('save').onclick = () => save('question')
  byId('save-detour').onclick = () => save('cosets')
  byId('resume').onclick = () => {
    try {
      const revisions = historyHere()
      if (!revisions) {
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
      if (!chosen) (record.short ? short : guided).checked = true
      goal.value = record.goal
      showGoal()
      report.value = record.report
      savedText = attempt.value = record.text
      seen = new Set(record.seen)
      showHelp()
      byId('solution').open = false
      for (const id of folds) byId(id).open = record.open.includes(id)
      if (short.checked && lamp) lamp.open = false
      listRevisions(revisions.length)
      revision.value = String(number)
      notice.textContent = 'Resumed revision ' + number + '.'
      byId(!short.checked && record.stop === 'cosets' ? 'cosets' : 'question').focus()
    } catch {
      notice.textContent = 'Could not resume. Your work remains on this page.'
    }
  }
  byId('discard').onclick = () => {
    if (!confirm('Erase this attempt and all its saved revisions in this browser?')) return
    try {
      localStorage.removeItem(key)
      savedText = attempt.value = ''
      goal.selectedIndex = report.selectedIndex = 0
      byId('return-goal').textContent = ''
      seen.clear()
      showHelp()
      for (const id of [...folds, 'solution']) byId(id).open = false
      listRevisions(0)
      byId('detour-notice').textContent = ''
      notice.textContent = 'All attempts for this question discarded.'
    } catch {
      notice.textContent = 'Browser storage unavailable. Could not discard saved attempts.'
    }
  }
  byId('bookmark').hidden = byId('pause').hidden = false
}
