// Keep both complete readings in the offline file. No history crosses the
// change of hypothesis, even if a reader returns through a different URL.
{
  const main = document.querySelector('main')
  const asked = new URLSearchParams(location.search).get('scope')
  const scope = ['one', 'every'].includes(asked) ? asked : main.dataset.default
  main.dataset.question += '.' + scope
  for (const part of main.querySelectorAll('[data-scope]')) {
    if (part.dataset.scope !== scope) part.remove()
  }
  for (const help of main.querySelectorAll('[data-help]')) help.id = help.dataset.help
}
