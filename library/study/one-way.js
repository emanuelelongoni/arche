const orbitPractice = (() => {
  const task = 'Which moves can we undo?'
  const prompt = [...document.querySelectorAll('[data-public]')]
  const form = {
    name: task, context: 'x.grp.cosets.one-way-ruler', key: 'arche.one-way', goals: [''],
    prompt: prompt.map(node => node.outerHTML).join('\n'),
    tools: prompt.at(-1).textContent.trim(),
  }
  return practiceHistory({ [task]: form }, task, (panel, visits, scope) => {
    panel.textContent = scope + '. The ruler also appears in the one-conjugator question. ' +
      'Help opened in other tabs is unknown. This record cannot establish independent work.'
  }, {
    subgroups: 'subgroup tests', compareRepairs: 'comparison of repairs',
    words: 'generated subgroups', letterHint: 'letter hint', symmetricHint: 'minimality hint', lettersCheck: 'generator solution',
    sideHint: 'coset hint', cancelHint: 'cancellation hint', sideCheck: 'coset solution',
  })
})()
