// Bind the shared M007 bookmark to just one of the two published questions.
const orbitPractice = (() => {
  const byId = id => document.getElementById(id)
  const forms = {}
  for (const [id, name] of [['binary', 'Doubling'], ['mixed', 'Mixed']]) {
    const prompt = [...document.querySelectorAll('#setting [data-public], #' + id + ' [data-public]')]
    forms[id] = {
      name, context: 'fld.return.' + id, key: 'arche.tower.' + id, goals: [''],
      prompt: prompt.map(node => node.outerHTML).join('\n'),
      tools: prompt.at(-1).textContent.replace(/\s+/g, ' '),
    }
  }
  const task = new URLSearchParams(location.search).get('practice') === 'mixed' ? 'mixed' : 'binary'
  if (task === 'mixed') {
    byId('mixed-note').after(byId('bookmark'))
    byId('binary').remove()
    byId('transfer').id = 'question'
    byId('fresh').id = 'attempt'
    document.querySelector('[for="fresh"]').htmlFor = 'attempt'
    document.querySelector('main').dataset.question = 'tower.mixed'
    for (const help of document.querySelectorAll('[data-help]')) help.id = help.dataset.help
    byId('to-mixed').remove()
    byId('to-binary').href = '?practice=binary#question'
  } else {
    byId('mixed').remove()
    byId('to-binary').remove()
    byId('to-mixed').href = '?practice=mixed#question'
  }
  byId('switch-note').hidden = false
  return practiceHistory(forms, task, (panel, visits, scope) => {
    panel.textContent = scope + '. Shared restriction method. Only saved visits here count in this comparison. Independence unassessed.'
  }, { guide: 'proofs and sources' })
})()
