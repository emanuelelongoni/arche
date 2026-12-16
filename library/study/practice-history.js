// Shared by routes using explicit, private saves. The mathematical identity
// of the task is authored by each route independently of its source label.
function practiceHistory(forms, task, describeTask, aids = {}) {
  const byId = id => document.getElementById(id)
  const reflection = ['progress', 'outcome', 'tools'].map(byId)
  const report = byId('report')
  function choice(select, value) {
    return [...select.options].find(option => option.value === value)?.label
  }
  let lampSeen = false
  const { detour = 'cosets', detourLabel = 'coset detour' } = document.querySelector('main').dataset
  let detourSeen = false
  const lamp = byId('lamp')
  if (lamp) {
    new MutationObserver(() => {
      if (lamp.open) lampSeen = true
    }).observe(lamp, { attributeFilter: ['open'] })
  }
  byId(detour)?.addEventListener('focus', () => { detourSeen = true })
  function valid(record) {
    const data = record.reflection
    return !Object.hasOwn(record, 'reflection') ||
      typeof data?.rules === 'string' && Number.isSafeInteger(data.savedAt) &&
      typeof data.exposure === 'boolean' &&
      typeof data.lamp === 'boolean' && typeof data.detour === 'boolean' &&
      reflection.every(field => choice(field, data[field.id]))
  }
  function capture(exposure) {
    const values = Object.fromEntries(reflection.map(field => [field.id, exposure ? '' : field.value]))
    return { ...values, savedAt: Date.now(), rules: forms[task].tools, exposure, lamp: lampSeen, detour: detourSeen }
  }
  const panel = byId('comparison')
  function close() {
    panel.hidden = true
    byId('compare').setAttribute('aria-expanded', 'false')
    panel.replaceChildren()
  }
  function restore(record) {
    close()
    lampSeen = record?.reflection?.lamp ?? record?.open.includes('lamp') ?? false
    detourSeen = record?.reflection?.detour ?? record?.stop === detour
    for (const field of reflection) field.value = record?.reflection?.[field.id] ?? ''
  }
  // Qualify a visit using only prior saves, never the reader’s answer check.
  // M007 bookmarks predate the visit times. Keep their exposure visible.
  function timeline(historyHere) {
    const visits = []
    const archives = []
    for (const form of Object.values(forms)) {
      const { revisions: records, others } = historyHere(form)
      if (others.length) archives.push({ form, others })
      records.forEach((record, i) => {
        // Earlier keyboard saves can have an open hint before its toggle ran.
        const seen = new Set([...record.seen, ...record.open.filter(id => id !== 'lamp')])
        visits.push({ record: { ...record, seen: [...seen] }, form, revision: i + 1 })
      })
    }
    const when = visit => visit.record.reflection?.savedAt ?? 0
    return { visits: visits.sort((a, b) => when(a) - when(b)), archives }
  }

  function qualify(visits, form) {
    const repeat = visits.some(v => v.form.context === form.context)
    const result = repeat ? 'Repeat' : (visits.length ? 'New context' : 'First saved task')
    if (visits.some(v => v.record.seen.includes('solution'))) return result + ' · Earlier solution opened'
    if (visits.some(v => v.record.seen.some(id => ['first', 'second'].includes(id)))) {
      return result + ' · Earlier hint opened'
    }
    if (visits.some(v => v.record.seen.length)) return result + ' · Other help opened'
    return result
  }

  function describe(visit, prior, labels, uncertain) {
    const { record, form, revision } = visit
    const help = record.seen.map(id => labels[id])
    if (record.open.includes('lamp') || record.reflection?.lamp) help.push('lamp')
    if (record.stop === detour || record.reflection?.detour) help.push(detourLabel)
    const details = record.reflection?.exposure ? ['Exposure only']
      : reflection.map(field => choice(field, record.reflection?.[field.id] ?? ''))
    if (record.reflection?.rules !== form.tools) details.push('Earlier tool rules unconfirmed')
    const scope = uncertain ? 'Transfer uncertain' : record.reflection ? qualify(prior, form) : 'Earlier bookmark · Time unknown'
    return [form.name, 'Revision ' + revision, scope, choice(report, record.report),
      ...details, help.join(', ') || 'No hints or solution recorded'].join(' · ')
  }

  function show(visits, labels, uncertain) {
    const scope = uncertain ? 'Other wording saved · Transfer uncertain' : visits.length ? qualify(visits, forms[task]) : 'No saved encounters'
    describeTask(panel, visits, scope)
    for (const form of new Set(visits.map(v => v.form))) {
      const tools = document.createElement('p')
      tools.className = 'note'
      tools.textContent = form.name + ' · ' + form.tools
      panel.append(tools)
    }
    const list = document.createElement('ol')
    visits.forEach((visit, index) => {
      const item = document.createElement('li')
      item.textContent = describe(visit, visits.slice(0, index), labels, uncertain)
      list.append(item)
    })
    panel.append(list)
  }

  function init(historyHere, labels, download, discardOthers) {
    // A second tab may have corrected or discarded these records.
    window.addEventListener('storage', close)
    window.addEventListener('pagehide', close)
    function exportPrivate() {
      if (!confirm('Download your saved history for all prompts on this route? This private file contains your writing. Keep it off shared devices.')) return
      try {
        const { visits, archives } = timeline(historyHere)
        if (!visits.length && !archives.length) {
          panel.textContent = 'Saved history unavailable. Nothing was downloaded.'
          return
        }
        const history = visits.map(({ form, record, revision }) => ({
          task: form.name, context: form.context, prompt: form.prompt, revision, record,
        }))
        for (const { form, others } of archives) {
          for (const { prompt, revisions } of others) {
            revisions.forEach((record, index) => history.push({
              task: form.name, otherVersion: true, context: null, prompt, revision: index + 1, record,
            }))
          }
        }
        download(new Blob([JSON.stringify(history, null, 2)], { type: 'application/json' }),
          'private-practice-history.json')
      } catch {
        panel.textContent = 'Could not download your saved history.'
      }
    }
    byId('compare').onclick = () => {
      if (!panel.hidden) return close()
      panel.hidden = false
      byId('compare').setAttribute('aria-expanded', 'true')
      try {
        const { visits, archives } = timeline(historyHere)
        show(visits, labels, archives.length > 0)
        for (const { form, others } of archives) {
          const discard = document.createElement('button')
          discard.textContent = 'Discard other versions of ' + form.name
          discard.onclick = () => {
            if (!confirm('Erase all saved revisions of the other wordings of ' + form.name + '? Keep this edition.')) return
            try {
              if (!discardOthers(form, others)) {
                panel.textContent = 'History changed. Close and reopen this comparison before discarding.'
                return
              }
              close()
            } catch {
              panel.textContent = 'Could not discard the other versions.'
            }
          }
          panel.append(discard)
        }
        if (visits.length || archives.length) {
          const button = document.createElement('button')
          button.textContent = 'Download private history'
          button.onclick = exportPrivate
          panel.append(button)
        }
      } catch {
        panel.textContent = 'History unavailable. Prior exposure is unknown.'
      }
    }
  }
  return { init, valid, capture, restore, close, aids }
}
