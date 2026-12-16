// The keys are exercise starts in the edition maps. Their shared problem
// successor determines a repeat. Each occurrence keeps its own revisions.
const orbitPractice = (() => {
  const byId = id => document.getElementById(id)
  const links = [...document.querySelectorAll('nav [data-task]')]
  const forms = {}
  for (const link of links) {
    const name = link.dataset.task
    const route = name === 'F.x5.13' ? 'reverse' : 'pair'
    const nodes = [...byId(route).querySelectorAll('[data-public]')]
    forms[name] = {
      name, context: 'x.order.transport.' + route, key: 'arche.order.' + name, goals: [''],
      prompt: nodes.map(node => node.outerHTML).join('\n'),
      tools: nodes.at(-1).textContent.replace(/\s+/g, ' '),
    }
  }
  const asked = new URLSearchParams(location.search).get('practice')
  const task = Object.hasOwn(forms, asked) ? asked : 'L.xB.9'
  const selected = links.find(link => link.dataset.task === task)
  if (task === 'F.x5.13') {
    byId('field-privacy').after(byId('bookmark'))
    byId('pair').remove()
    byId('field-attempt').id = 'attempt'
    document.querySelector('[for="field-attempt"]').htmlFor = 'attempt'
    document.querySelector('.pair-link').href = '?practice=F.xA.9#question'
    byId('family').id = 'question'
    document.querySelector('[href="#family"]').href = '#question'
    for (const hint of document.querySelectorAll('[data-help]')) hint.id = hint.dataset.help
    document.title = 'Which way is up? · Archē'
  } else {
    byId('reverse').remove()
    byId('edition').textContent = selected.textContent.split(' · ')[0] + ' · ' + task
    document.querySelector('.field-link').href = '?practice=F.x5.13#fixing'
  }
  selected.remove()
  document.querySelector('main').dataset.question = 'order.' + task
  document.querySelector('nav').hidden = byId('switch').hidden = false
  return practiceHistory(forms, task, (panel, visits, scope) => {
    panel.textContent = scope + '. The three appendix exercises are equivalent. ' +
      'All ask for both binary identities. Exercise 5.13 changes the direction and the family, ' +
      'but the method may already be familiar. Answers are self-reported. No credit is awarded. Independence unassessed.'
  }, {
    diagram: 'four bags', conventions: 'conventions', uses: 'book comparison', pairGuide: 'pair evidence',
    interval: 'interval solution', intervalHint: 'interval hint',
    blue: 'printed answer', bitsHint: 'extra bits hint', bits: 'two failures', fieldHint: 'field hint',
    fieldCheck: 'field solution', fieldGuide: 'field evidence',
  })
})()
