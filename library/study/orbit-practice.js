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

  return practiceHistory(forms, task, (panel, visits, scope) => {
    if (task === 'fibre') {
      panel.textContent = scope + (visits.some(v => v.form === forms.fibre)
        ? ' · A fibre encounter is already saved.' : ' · No saved fibre encounter for this wording.')
    } else {
      panel.textContent = 'Moves and Map are equivalent. ' + scope + '.'
    }
    panel.append(' A shared strategy may be familiar after a hint or solution. All three ask for every solution given one. Moves and Map also ask for the pairing. Fibre asks for tests on both sides. Answers are self-reported. No credit is awarded. Independence unassessed.')
  })
})()
