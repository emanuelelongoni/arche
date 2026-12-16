// The same ring conventions apply to two distinct questions.
const orbitPractice = (() => {
  const byId = id => document.getElementById(id)
  const forms = {}
  for (const [id, name] of [['sentence', 'Sentence'], ['matrix', 'Matrix']]) {
    const prompt = [...document.querySelectorAll('#setting [data-public], #' + id + ' [data-public]')]
    forms[id] = {
      name, context: 'ring.divisors.' + id, key: 'arche.divisors.' + id, goals: [''],
      prompt: prompt.map(node => node.outerHTML).join('\n'),
      tools: prompt.at(-1).textContent.replace(/\s+/g, ' '),
    }
  }
  const task = new URLSearchParams(location.search).get('practice') === 'matrix' ? 'matrix' : 'sentence'
  if (task === 'matrix') {
    byId('matrix-note').after(byId('bookmark'))
    byId('sentence').remove()
    byId('transfer').id = 'question'
    byId('fresh').id = 'attempt'
    document.querySelector('[for="fresh"]').htmlFor = 'attempt'
    document.querySelector('main').dataset.question = 'divisors.matrix'
    for (const help of document.querySelectorAll('[data-help]')) help.id = help.dataset.help
    byId('to-sentence').href = '?practice=sentence#question'
  } else {
    byId('matrix').remove()
    byId('to-matrix').href = '?practice=matrix#question'
  }
  byId('switch-note').hidden = false
  return practiceHistory(forms, task, (panel, visits, scope) => {
    panel.textContent = scope + '. Both tasks test cancellation. Only saved visits here count. Independence unassessed.'
  }, { guide: 'proofs and sources' })
})()
