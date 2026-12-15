// Bind the controls before reader.js detaches the folded content.
const lamps = document.getElementById('lamps')
const left = document.getElementById('left')
const right = document.getElementById('right')

function tryDesk() {
  const request = '(' + Number(left.checked) + ', ' + Number(right.checked) + ')'
  const outcome = left.checked || right.checked
    ? 'Missed request. The desk can only show (0, 0).'
    : 'One code works. This is the request the test can make.'
  lamps.querySelector('output').value = request + ' · ' + outcome
}

lamps.hidden = false
lamps.addEventListener('change', tryDesk)
tryDesk()

const form = document.querySelector('form')
const rule = document.getElementById('rule')
const feedback = form.querySelector('output')

const lattice = document.getElementById('lattice')
const latticeHelp = lattice.querySelectorAll('details')
lattice.hidden = true

function compareRule(text) {
  const name = text.trim().replaceAll('ℤ', 'Z').toLowerCase().replace(/\s+/g, ' ').replace(/^the /, '')
  if (/^(all (groups|sources|objects)|every (group|source|object))( s)?$/.test(name) ||
      ['every s', 'all s', '∀s', '∀ s'].includes(name)) {
    return 'Fixture match · Test each source group and require exactly one answer to each request. ' +
      'This rule extends to any category by taking every object there as a source.'
  }
  if (['z', '(z, +)', '(z,+)', 'integers', 'integers under addition', 'additive group of integers',
       'infinite cyclic', 'infinite cyclic group', 'free group on one generator'].includes(name)) {
    return 'Fixture match · Scope here is groups only. Try sending 1 in ℤ to whichever setting you want. ' +
      'Why should that determine the whole homomorphism?'
  }
  if (/^z\s*×\s*z$/.test(name) || name === 'z²') {
    lattice.hidden = false
    return 'Fixture match · Groups only. Can you use one coordinate at a time? A separate argument follows.'
  }
  if (['1', '𝟙', 'trivial group', 'one-element group', 'terminal object', 'terminal group'].includes(name)) {
    return 'This fails in groups. The desk with one code passes while missing (1, 0). ' +
      'Try the desk above to see why.'
  }
  return 'Ungraded. Keep your idea for comparison.'
}

form.hidden = false
form.addEventListener('submit', event => {
  event.preventDefault()
  feedback.value = compareRule(rule.value)
  feedback.hidden = false
})
rule.addEventListener('input', () => {
  lattice.hidden = true
  lattice.open = false
  for (const aid of latticeHelp) aid.open = false
  feedback.hidden = true
  feedback.value = ''
})
