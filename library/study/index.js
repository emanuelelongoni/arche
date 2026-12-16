// Filter the public list on this page. No lesson text, history or URL parameters.
const lookup = document.getElementById('lookup')
const query = lookup.querySelector('input')
const clear = lookup.querySelector('button')
const statusLine = lookup.querySelector('[role=status]')
const browse = document.querySelector('.shelves nav')
const techniques = document.getElementById('methods')
const readings = document.getElementById('readings')

function words(text) {
  return text.toLowerCase().normalize('NFD').replace(/\p{Mark}/gu, '')
    .replace(/\b([sabflr])\.x?(?=\w)/g, '$1 ') // B.x3.5 and B 3.5
    .replace(/\bexercise\b/g, '')
    .match(/[a-z0-9]+(?:\.\w+)*/g) || []
}

// The same links offer technique names with or without scripting.
const methods = new Map(Array.from(techniques.querySelectorAll('a'),
  link => [link.href, words(link.parentElement.textContent)]))

// Match numbers and short edition labels exactly. 3.1 must not find 3.10.
function matches(term, labels) {
  if (term.length <= 2 || /\d/.test(term)) return labels.includes(term)
  return labels.some(label => label.includes(term))
}

function filter() {
  const filtering = query.value.trim() !== ''
  const terms = words(query.value)
  let count = 0
  for (const section of readings.children) {
    const source = words(section.querySelector('h3').textContent + ' ' + section.querySelector('p').textContent)
    for (const item of section.querySelectorAll('li')) {
      const labels = source.concat(words(item.textContent), methods.get(item.querySelector('a').href) || [])
      item.hidden = filtering && (!terms.length || !terms.every(term => matches(term, labels)))
      if (!item.hidden) count++
    }
    section.hidden = !section.querySelector('li:not([hidden])')
  }
  clear.hidden = !filtering
  browse.hidden = filtering
  statusLine.textContent = count ? count + (count === 1 ? ' reading' : ' readings') :
    'No readings found. Try a topic or clear the search to browse.'
}

query.addEventListener('input', filter)
clear.addEventListener('click', () => {
  query.value = ''
  filter()
  query.focus()
})
lookup.hidden = false
filter()
