// Pick a published formulation before the bookmark and download capture it.
// Only the wording changes between Moves and Map. Both share the same help.
const orbitPractice = (() => {
  const byId = id => document.getElementById(id)
  const asked = new URLSearchParams(location.search).get('practice')
  const task = ['map', 'fibre'].includes(asked) ? asked : 'moves'
  const original = [...document.querySelectorAll('[data-public]')]
  const map = byId('map').content.querySelector('[data-public]')
  const fibre = byId('fibre').content
  const goals = [...byId('goal').options].map(option => option.value)
  const forms = {
    moves: { name: 'Moves', context: 'action', key: 'arche.orbit-stabiliser', goals, nodes: original },
    map: { name: 'Map', context: 'action', key: 'arche.orbit-map', goals, nodes: [...original.slice(0, -1), map] },
    fibre: { name: 'Fibre', context: 'homomorphism', key: 'arche.orbit-fibre', goals: [''], nodes: [...fibre.querySelectorAll('[data-public]')] },
  }
  const rules = node => node.textContent.replace(/\s+/g, ' ')
  forms.moves.tools = forms.map.tools = rules(byId('moves-tools'))
  forms.fibre.tools = rules(fibre.getElementById('fibre-tools'))
  for (const form of Object.values(forms)) {
    form.prompt = form.nodes.map(node => node.outerHTML).join('\n')
  }
  if (task === 'map') original.at(-1).replaceWith(map)
  if (task === 'fibre') {
    document.title = 'Which inputs look alike? · Archē'
    document.querySelector('header span').textContent = 'Group homomorphisms'
    byId('moves-entry').replaceWith(fibre)
    original.at(-1).remove()
    byId('goal').parentElement.remove()
    for (const part of document.querySelectorAll('.guided')) part.remove()
    byId('second').remove()
    byId('solution').remove()
    byId('first').replaceWith(byId('fibre-help').content)
  }
  document.querySelector('main').dataset.question = forms[task].key.slice('arche.'.length)
  document.querySelector('[data-task="' + task + '"]').remove()
  byId('practice').hidden = false

  const reflection = ['progress', 'outcome', 'tools'].map(byId)
  const report = byId('report')
  function choice(select, value) {
    return [...select.options].find(option => option.value === value)?.label
  }
  let lampSeen = false
  let detourSeen = false
  const lamp = byId('lamp')
  if (lamp) {
    new MutationObserver(() => {
      if (lamp.open) lampSeen = true
    }).observe(lamp, { attributeFilter: ['open'] })
  }
  byId('cosets')?.addEventListener('focus', () => { detourSeen = true })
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
    detourSeen = record?.reflection?.detour ?? record?.stop === 'cosets'
    for (const field of reflection) field.value = record?.reflection?.[field.id] ?? ''
  }
  // Qualify a visit using only prior saves, never the reader’s answer check.
  // M007 bookmarks predate the visit times. Keep their exposure visible.
  function timeline(historyHere) {
    const visits = []
    for (const form of Object.values(forms)) {
      const records = historyHere(form)
      if (!records) return null
      records.forEach((record, i) => {
        // Earlier keyboard saves can have an open hint before its toggle ran.
        const seen = new Set([...record.seen, ...record.open.filter(id => id !== 'lamp')])
        visits.push({ record: { ...record, seen: [...seen] }, form, revision: i + 1 })
      })
    }
    const when = visit => visit.record.reflection?.savedAt ?? 0
    return visits.sort((a, b) => when(a) - when(b))
  }

  function qualify(visits, form) {
    const repeat = visits.some(v => v.form.context === form.context)
    const result = repeat ? 'Repeat' : (visits.length ? 'New context' : 'First saved task')
    if (visits.some(v => v.record.seen.includes('solution'))) return result + ' · Earlier solution opened'
    if (visits.some(v => v.record.seen.length)) return result + ' · Earlier hint opened'
    return result
  }

  function describe(visit, prior, labels) {
    const { record, form, revision } = visit
    const help = record.seen.map(id => labels[id])
    if (record.open.includes('lamp') || record.reflection?.lamp) help.push('lamp')
    if (record.stop === 'cosets' || record.reflection?.detour) help.push('coset detour')
    const details = record.reflection?.exposure ? ['Exposure only']
      : reflection.map(field => choice(field, record.reflection?.[field.id] ?? ''))
    if (record.reflection?.rules !== form.tools) details.push('Earlier tool rules unconfirmed')
    const scope = record.reflection ? qualify(prior, form) : 'Earlier bookmark · Time unknown'
    return [form.name, 'Revision ' + revision, scope, choice(report, record.report),
      ...details, help.join(', ') || 'No hints or solution recorded'].join(' · ')
  }

  function show(visits, labels) {
    const scope = visits.length ? qualify(visits, forms[task]) : 'No saved encounters'
    if (task === 'fibre') {
      panel.textContent = scope + (visits.some(v => v.form === forms.fibre)
        ? ' · A fibre encounter is already saved.' : ' · No saved fibre encounter.')
    } else {
      panel.textContent = 'Moves and Map are equivalent. ' + scope + '.'
    }
    panel.append(' A shared strategy may be familiar after a hint or solution. All three ask for every solution given one. Moves and Map also ask for the pairing. Fibre asks for tests on both sides. Answers are self-reported. No credit is awarded. Independence unassessed.')
    for (const form of new Set(visits.map(v => v.form))) {
      const tools = document.createElement('p')
      tools.className = 'note'
      tools.textContent = form.name + ' · ' + form.tools
      panel.append(tools)
    }
    const list = document.createElement('ol')
    visits.forEach((visit, index) => {
      const item = document.createElement('li')
      item.textContent = describe(visit, visits.slice(0, index), labels)
      list.append(item)
    })
    panel.append(list)
  }

  function init(historyHere, labels, download) {
    // A second tab may have corrected or discarded these records.
    window.addEventListener('storage', close)
    window.addEventListener('pagehide', close)
    function exportPrivate() {
      if (!confirm('Download your saved history for all three prompts? This private file contains your writing. Keep it off shared devices.')) return
      try {
        const visits = timeline(historyHere)
        if (!visits?.length) {
          panel.textContent = 'Saved history unavailable. Nothing was downloaded.'
          return
        }
        const history = visits.map(({ form, record, revision }) => ({
          task: form.name, context: form.context, prompt: form.prompt, revision, record,
        }))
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
        const visits = timeline(historyHere)
        if (!visits) {
          panel.textContent = 'The question has changed. Prior exposure is unknown.'
          return
        }
        show(visits, labels)
        if (visits.length) {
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
  return { init, valid, capture, restore, close }
})()
