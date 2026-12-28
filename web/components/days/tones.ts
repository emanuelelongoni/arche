// A plucked string, made from its first overtones. Sound begins only when somebody presses a button.
let context: AudioContext | null = null;

/** Plays notes given by their frequencies, all at once or each some seconds after the one before. */
export function pluck(frequencies: number[], apart = 0, long = 2.6) {
  try {
    context ??= new AudioContext();
    void context.resume();
    const begin = context.currentTime + 0.03;
    frequencies.forEach((f, i) => {
      const at = begin + i * apart;
      for (let k = 1; k <= 7; k++) {
        const wave = context!.createOscillator();
        const loud = context!.createGain();
        wave.frequency.value = f * k;
        const most = (0.17 / frequencies.length ** (apart ? 0 : 0.5)) * k ** -1.25;
        loud.gain.setValueAtTime(0, at);
        loud.gain.linearRampToValueAtTime(most, at + 0.006);
        loud.gain.exponentialRampToValueAtTime(0.0002, at + long / k ** 0.45);
        wave.connect(loud).connect(context!.destination);
        wave.start(at);
        wave.stop(at + long);
      }
    });
  } catch {
    // No sound on this device. The picture says the same.
  }
}
