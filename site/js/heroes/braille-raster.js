/* Post 5. "A thousand letters", the Braille picture, turned on its side: each of its twenty columns is a row here
   and time runs to the right. Below is the picture as it was posted, 129 lines of 20 characters. A character holds
   eight places of sixteen seconds, read across and then down.
   The dated posts are laid over it. For any shift of their times the figure looks again for the best opening second
   and the best pairing of names with columns, so a shifted clock gets the same help as the true one. */
{
  const PICTURE = `
⠄⠀⢀⠀⢀⠀⢀⣂⢀⢀⠫⠀⠀⢀⢀⡀⢀⠀⠀⠀
⠀⠀⠀⡈⠠⠀⠄⡐⠐⠌⠸⠔⠀⠂⠂⠔⠘⠃⠀⠁
⠀⠀⠀⠀⠀⠀⠀⢁⠁⠀⢀⠐⠀⠀⠐⠀⠀⠅⠀⠀
⠀⠀⠀⠀⠀⠀⠀⠤⠤⠀⠠⠀⠀⠀⠀⠀⠀⢂⠀⠈
⢀⠈⠀⢐⢀⠀⠀⠁⠡⡐⣗⠀⠀⢀⠁⠀⡂⠘⢀⡄
⠀⠀⠐⠄⠀⠈⠀⢁⠠⠀⡉⠁⠀⠁⣀⠀⠀⢨⠀⠀
⠀⠠⠂⠀⠀⠀⠀⠀⠀⠀⠀⠀⠐⠀⠀⠀⠀⠀⠀⠀
⠀⠀⠀⠀⠀⠀⠀⢒⡀⠀⠁⠀⠀⡀⠈⠀⠀⠀⠀⠠
⠀⠀⡀⠀⠀⠀⠁⣐⠌⠐⡡⠀⠀⠀⠈⠀⠀⠀⠀⠀
⠀⠀⠀⠈⠀⠀⠀⠀⠀⢀⠄⠀⠀⠁⠁⠀⠀⠀⠄⠀
⠀⠀⠀⠀⠀⠀⠀⠃⡈⠀⠓⠀⠀⠀⠀⠀⠀⠄⠈⠀
⠀⠀⠀⠀⠀⠀⠀⠌⠠⠁⡈⠀⠀⠊⠠⠠⠀⠁⠀⢀
⠀⠀⠀⠀⠀⠀⠀⡬⠀⠀⠠⠀⠀⠀⢀⠀⠀⠀⠅⠀
⠀⠀⠐⠀⠀⠀⠀⡈⠀⠀⢠⠀⠀⠀⠠⠀⠀⠀⠀⠀
⠀⠀⠀⠐⠀⠈⠀⣒⠀⠈⢐⠀⠀⠊⠠⡈⢀⠠⠀⠀
⠀⠀⢀⠀⠀⠀⠀⢀⠀⠀⠂⠀⠀⠢⠂⠀⠀⠀⠀⠀
⠀⠀⢀⠀⠀⠀⠀⢂⠀⠀⠁⠀⠀⠀⠠⠀⠀⠀⠐⡀
⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠐⠀⠀⡀⠀⠀⠀⠀⠀⠀
⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠘⠀⠀⠀⠀⠀⠀
⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀
⠀⠀⡀⠀⠀⠀⠀⠀⠐⡀⡀⠀⠀⠀⠄⠀⠀⡀⠀⠀
⠀⠀⠀⠀⠀⠂⠀⠂⠀⠀⠠⠀⠀⠀⡀⠀⠀⠠⠀⠈
⠀⠀⠀⠀⠀⠀⠀⠂⠄⠀⠂⠀⢀⠂⠓⠠⠀⠀⠈⠀
⠀⠀⠂⠀⠀⢀⡂⡠⠀⠀⡄⠀⠀⠠⠂⠌⠐⢀⠀⠀
⠀⠀⠀⠀⠀⠀⠁⢃⠢⠀⡄⠀⠀⢑⡢⠈⠙⠉⠀⡀
⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠁⠀⠀⠀⠀⠀⠀
⠀⠀⢀⠀⠀⠀⠀⢀⠀⠀⠠⠀⢀⠀⠀⠀⡀⠀⠀⠀
⠀⠂⠀⠀⠀⠀⠀⣡⠀⠀⡁⠀⠀⡐⠀⠀⠠⠀⠀⠀
⠀⠐⠀⠀⠀⠀⠀⠅⠒⠂⠐⠀⠐⠑⠁⠑⠜⠀⠐⠄
⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀
⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀
⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀
⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀
⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀
⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀
⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀
⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀
⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀
⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀
⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀
⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀
⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀
⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀
⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀
⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀
⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀
⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀
⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀
⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀
⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀
⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀
⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀
⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀
⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀
⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀
⠀⡀⠠⠄⠀⠄⠠⠠⠄⡀⠠⠀⠠⠄⠠⠀⠄⢀⠄⠤
⠀⠀⣒⠀⠀⠀⠀⢀⠐⠄⠠⠀⠠⣿⠄⠀⡈⠀⠀⠔
⠀⠂⠈⠐⠀⠄⠀⡱⢆⠈⠠⠀⠀⣟⠢⡀⠀⠐⡀⠉
⠀⠀⠀⠀⠀⠀⠀⡦⠀⢀⠀⠀⠀⢓⠀⠀⠀⠀⡂⠀
⠀⠀⠠⠘⠀⠀⠂⡂⠀⠀⡀⠀⠀⢐⠀⡌⠀⠠⠀⠀
⠀⠀⠀⠀⠀⠀⠀⠁⠀⠀⠀⠀⠀⢁⠈⠀⠈⠀⠃⠆
⠀⠀⠀⠂⠀⠀⠀⠈⢀⠀⡂⠀⡢⢀⠀⠀⠠⠀⠁⠀
⠀⠁⠂⠀⠀⠀⠀⠀⠀⠀⠄⠀⠀⠀⠂⠀⠙⠂⡘⠀
⠀⡀⢂⠀⠀⠀⠠⠐⠐⣀⠀⠀⠄⠄⢀⠀⠀⠀⠀⠄
⠀⠂⠀⠀⠀⠀⠄⠀⠀⠈⠀⠀⠝⢈⠹⠊⡁⠀⠍⠀
⠀⠀⡉⠉⠀⠀⠄⠀⡀⠠⢄⠀⠂⡒⢢⠀⢾⠀⠀⠀
⠀⠈⠂⠀⠀⠒⠈⠠⠄⠁⡄⠀⠀⠀⢀⡰⢀⠔⠠⠔
⠀⠀⢀⠐⠀⠀⠀⣈⠀⠐⠀⠀⠂⠉⠂⠂⠋⠀⠂⠐
⠀⠀⠀⠢⠀⠠⢀⠢⠂⠊⠁⠀⠀⢀⢀⡢⡀⠀⠂⠄
⠀⠀⠀⠡⠀⢀⢀⡒⠀⠀⠀⠀⢂⠂⠀⠀⠡⠀⠀⠀
⠀⠀⠔⠀⠀⠠⢓⢵⠈⠠⠠⠀⠀⣽⠠⠨⠘⡤⢀⠀
⠀⠀⠠⠀⠀⡀⠂⢷⠀⠂⠂⠀⠀⢒⡈⠀⠁⠀⡈⡀
⠀⠀⠀⠄⠀⡀⠀⠨⠂⠠⠁⠀⠀⠳⠏⠀⡁⠀⠀⠀
⠀⠀⠀⡀⠀⠀⠀⡐⠀⢦⠔⠀⠀⠀⠂⠀⠀⠀⠀⠀
⠀⠀⠀⠀⠀⠀⠁⡁⠀⠉⡀⠀⠂⠎⢀⠀⠒⠀⠀⠀
⠀⠀⠀⠠⠀⠀⠀⠀⠀⠔⠀⠀⠀⢀⠐⠀⠐⠀⠀⠀
⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠁⠠⠁⠀⠀⠀⠀
⠀⠀⠀⠐⠀⠄⠀⠀⠀⡸⠈⠀⠀⠀⠱⢴⣢⠂⢠⣀
⠀⠠⠠⠁⠀⠀⠀⠀⠀⡠⠀⠀⠀⢀⡀⠀⡁⠀⠀⠀
⠀⠀⠀⠀⠀⠀⠀⢀⠀⢀⡀⠀⠀⠀⠀⠀⠀⠀⠀⠀
⠀⠀⠀⠀⠀⠀⠀⠁⠀⠀⠀⠀⠅⠐⠋⠑⠈⠀⢀⠀
⠀⠀⠀⠀⠀⠀⠀⠈⠄⠀⠈⠀⠂⠈⠄⠐⡠⠀⠀⠀
⠀⠀⠁⠀⠀⡃⠀⠀⠀⠀⠀⠀⠀⣠⠒⠀⠀⠐⣁⠀
⠀⡐⠀⠀⠀⡀⠀⡀⠠⠀⠁⠀⠀⡠⡊⠀⠀⠀⠤⠀
⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠁⠀⢀⠀⡁⠀⠀⠀⠐⠀
⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠁⠀⠀⠄⠁⠀⠀⠀
⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠄⠀
⠀⠀⠀⠠⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀
⠀⠀⠀⠀⠀⡀⠀⠀⠐⠀⠀⠀⠀⠀⠀⠀⠀⠀⠁⠀
⠀⠄⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠐⠀⠀⠀⠀⠀⠀⠀
⠀⠀⢀⠀⠀⠀⢀⠀⠀⠀⡀⠀⠀⠀⠀⠀⠀⠀⠀⠀
⠀⠈⠁⠁⠀⢢⠆⠐⠄⠀⠀⠀⠂⣥⠈⠄⠁⠀⡀⠀
⠀⠄⠀⠀⠀⠄⣤⠀⡀⠄⠀⠀⠀⢡⠀⠀⠀⠀⠀⠂
⠀⠉⠀⠀⠀⡬⡱⠈⠀⢀⠀⠀⠀⠏⠀⠀⠈⠀⠀⠀
⠀⠀⠀⠀⠀⢂⠀⠀⠀⠀⠀⠀⠀⠄⡀⠀⠁⠀⠀⢀
⠀⠀⠀⠀⠀⠀⠀⠐⠀⠀⠀⠀⠀⠁⢀⠀⠀⠀⠀⠀
⠀⠀⠀⠀⠀⠀⠀⠀⠐⠀⠘⠀⠀⠠⠀⠀⠀⠠⠀⠀
⠀⠀⠀⠀⠀⠂⠀⠈⠀⠀⢄⠀⠀⠀⠂⠀⠀⠀⠀⠀
⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠄⠀⠀⡀⠀⠀⠌⠀⠀⠠
⠀⠀⢀⠈⠀⡀⠀⠀⠀⠀⢀⠀⠀⠈⠀⠀⠀⠄⡀⠀
⠀⠠⠀⠀⠀⡠⠀⠀⠀⠀⡀⠀⠀⠐⠁⠀⠀⠀⠈⠀
⠀⠀⠀⠀⠀⠠⠀⠀⡀⠐⠒⠀⠌⠂⠐⠢⠀⢴⠀⠀
⠀⠅⠀⠀⠀⠀⠁⠄⠰⠀⠊⠀⠄⠀⡁⠢⢂⠡⠅⡀
⠀⡀⠀⠀⠀⠀⠀⠀⠀⡐⠐⠀⠀⠈⠀⠀⠁⠀⠀⠀
⠀⠀⠀⠀⠀⠀⠀⢀⠐⠀⠀⠀⢁⠀⡀⠈⢀⠀⠠⠀
⠀⠀⠀⠀⠀⠀⠀⠀⢀⠀⠀⠀⠠⠀⠀⠀⠀⠀⣠⠁
⠀⠐⡀⠀⠀⠀⠀⠀⠊⠀⠀⠀⠀⢈⠀⠀⠀⠀⠀⠀
⠀⠀⠀⠀⠀⠀⠀⡁⠀⠠⠀⠀⠀⠄⠀⠀⠀⠀⠀⠀
⠀⠀⠀⠀⠀⠀⠀⠂⡠⠀⠀⠀⠀⠀⠀⠀⠀⠀⠄⠀
⠀⠀⠀⠀⠀⠀⠀⠈⡀⠀⠁⠀⠀⠀⠀⠀⠀⠀⡀⠀
⠀⠁⡀⠀⠀⠀⠀⠰⠀⠔⠀⠀⢀⠐⠁⡀⠔⠀⠀⠀
⠀⠠⠀⠀⠀⠀⠁⠀⢀⠐⠈⠀⠀⠀⠠⠀⠀⠀⠀⠀
⠀⠀⠀⠀⠀⠀⠠⠀⠀⠀⠀⠀⠀⠁⡀⠀⠀⠊⠀⠀
⠀⠀⠀⠀⠀⠠⠄⠀⠀⠀⠀⠀⠂⠀⠀⠀⠀⡁⠀⢀
⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⠂⠀⠀⠀⠀⠀⠀⠀
⠀⠀⠔⠀⠀⠀⠀⠁⠀⠀⠀⠀⠀⡠⠀⠀⠀⠀⠀⠀
⠀⠀⠈⠀⠀⠂⠀⠀⠈⠀⠡⠀⠀⡀⠂⠀⠃⠐⠐⠀
⠀⠈⠀⠀⠀⢊⠁⠀⠂⠀⠀⠀⠀⡊⢀⠀⠄⠐⠠⡉
⠀⠐⠈⠂⠀⠀⠀⠄⡀⠁⠄⠀⠀⠨⠀⠠⠈⠀⠀⡀
⠀⠀⠀⠀⠀⠀⠀⠀⠈⠄⠀⠀⠁⠔⠀⠀⠀⢀⠁⠀
⠀⠀⠀⠀⠀⠀⠀⠀⠀⠀⡀⠀⠀⡄⠂⠀⠐⠀⠡⠀
⠀⠠⠀⠀⠀⠀⡀⠀⠀⠀⠀⠀⠀⡀⠀⠀⠀⠀⠀⠀
⠀⠀⠀⡀⠀⠀⠀⠀⠀⠀⢀⠀⠀⡀⠁⠀⠐⠀⠂⠁
⠀⠐⠌⠀⠀⠀⠀⠀⠀⡀⠠⠀⠀⠐⠈⠈⠐⠀⠀⠀
⠀⠀⠀⠀⠀⠀⡄⠀⠀⠀⠁⠀⠀⠄⠁⠄⠀⠈⠈⠀
⠀⠈⠠⠀⠀⠄⠀⠀⠀⠀⠆⠀⠀⠆⠀⢈⠀⠀⠀⠈
⠀⢀⠀⠀⠀⠀⠀⠀⠠⢀⢀⠀⠀⡀⠀⠠⠀⠈⠁⠀
⠀⢀⠠⠁⠀⠀⠀⠀⠀⢀⠁⠀⠀⠈⢀⠐⠀⠠⠂⠂
⠀⠀⠀⠀⠀⠀⠀⠀⠀⠈⠀⠀⠐⠔⠀⠑⠂⠀⠈⠀`.trim().split("\n");
  const VOICES = 20, LINES = PICTURE.length, SLOTS = 8 * LINES, PLACE = [0, 3, 1, 4, 2, 5, 6, 7];   // the Braille bit of each place
  const bits = PICTURE.map((l) => [...l].map((ch) => ch.codePointAt(0) - 0x2800));
  const DOTS = Array.from({ length: VOICES }, (_, v) => bits.flatMap((l, i) => PLACE.flatMap((b, k) => ((l[v] >> b) & 1 ? [8 * i + k] : []))));
  const has = DOTS.map((d) => { const a = new Uint8Array(SLOTS); d.forEach((s) => { a[s] = 1; }); return a; });

  // seconds after 20:00 on 17 December, Pacific time
  const AUTHORISED = 1493, FIRST = 1512, WINDOW = 48, OPENS = 1529;   // slot 0 opens in one of the 48 seconds from FIRST on
  const LEFT = [0, 4, 11], LIVE = [...Array(VOICES).keys()].filter((v) => !LEFT.includes(v));
  const AGENTS = ["Laplace", "Hilbert", "Volta", "Lead agent", "Darwin", "Hooke", "Fermat", "Copernicus", "Turing", "Russell", "Bohr", "Linnaeus", "Faraday", "Averroes", "Hume", "Popper", "Beauvoir"];
  // the 39 dated posts used in the fit: [seconds, agent]
  const POSTS = [[2143, 1], [2149, 4], [2167, 12], [2214, 2], [2218, 6], [3482, 2], [9150, 3], [9241, 3], [9632, 3], [9765, 3], [10118, 5], [10238, 3], [10328, 2], [10353, 12], [11514, 0], [12019, 10], [12079, 0], [13203, 5], [13222, 13], [13375, 5],
    [13619, 14], [13639, 3], [13660, 8], [13751, 3], [13873, 0], [13993, 6], [14059, 3], [14540, 14], [14616, 10], [15614, 7], [15971, 7], [16439, 14], [16458, 3], [16686, 5], [16887, 14], [17140, 16], [17357, 3], [17596, 3], [17800, 3]];
  // which agents posted often enough, half hour by half hour, to have written each column (bit i for AGENTS[i])
  const CAN = { 1: 53933, 2: 23133, 3: 57311, 5: 122797, 6: 57229, 7: 1288, 8: 50948, 9: 37775, 10: 8, 12: 59180, 13: 4096, 14: 37517, 15: 21005, 16: 4621, 17: 49924, 18: 4620, 19: 56029 };
  // the best score at each shift from -40 to 40 minutes, 48 seconds apart; the figure works out the one on show
  const STEP = 48, MOST = 2400, SCORES = [5, 6, 6, 5, 3, 5, 5, 4, 5, 5, 5, 6, 6, 6, 5, 6, 7, 7, 6, 4, 10, 7, 7, 7, 6, 5, 6, 5, 4, 5, 7, 6, 6, 7, 4, 6, 6, 7, 8, 5, 8, 9, 6, 7, 6, 8, 7, 5, 7, 10, 22, 6, 7, 6, 8, 9, 9, 6, 5, 8, 6, 5, 5, 6, 6, 6, 6, 8, 10, 9, 5, 8, 6, 6, 6, 9, 6, 6, 6, 4, 8, 8, 6, 4, 6, 5, 5, 7, 6, 5, 4, 5, 6, 5, 6, 5, 3, 4, 6, 5, 6];
  // the columns with one best name, and how it is held: "counts" by the counts alone, or by that many hits
  const NAMES = { 1: ["Hooke", "counts"], 2: ["Fermat", 1], 5: ["Beauvoir", "counts"], 9: ["Hilbert", 1], 10: ["Lead agent", "counts"], 12: ["Averroes", "counts"], 13: ["Faraday", "counts"], 14: ["Copernicus", 2], 15: ["Volta", 1], 16: ["Laplace", "counts"], 17: ["Hume", 3], 18: ["Russell", 1], 19: ["Darwin", 1] };

  /** The pairing of agents with the live columns that puts most posts on dots (Hungarian method), slot 0 opening at `opens`. */
  function pair(shift, opens) {
    const n = LIVE.length, hits = Array.from({ length: n }, () => Array(n).fill(0));
    for (const [sec, a] of POSTS) { const s = Math.floor((sec + shift - opens) / 16); if (s >= 0 && s < SLOTS) LIVE.forEach((v, i) => { hits[i][a] += has[v][s]; }); }
    const cost = (i, a) => ((CAN[LIVE[i]] >> a) & 1 ? -hits[i][a] : 1000), u = Array(n + 1).fill(0), w = Array(n + 1).fill(0), p = Array(n + 1).fill(0), way = Array(n + 1).fill(0);
    for (let i = 1; i <= n; i++) {
      const low = Array(n + 1).fill(1e9), used = Array(n + 1).fill(false);
      let j = 0; p[0] = i;
      do {
        used[j] = true;
        let step = 1e9, to = 0;
        for (let k = 1; k <= n; k++) if (!used[k]) {
          const x = cost(p[j] - 1, k - 1) - u[p[j]] - w[k];
          if (x < low[k]) { low[k] = x; way[k] = j; }
          if (low[k] < step) { step = low[k]; to = k; }
        }
        for (let k = 0; k <= n; k++) if (used[k]) { u[p[k]] += step; w[k] -= step; } else low[k] -= step;
        j = to;
      } while (p[j]);
      while (j) { p[j] = p[way[j]]; j = way[j]; }
    }
    const lane = Array(n); let score = 0;
    for (let k = 1; k <= n; k++) { lane[k - 1] = LIVE[p[k] - 1]; score += hits[p[k] - 1][k - 1]; }
    return { score, opens, lane };   // lane[agent] is a column
  }
  /** The same with the best opening second. */
  const fit = (shift) => { let best = null; for (let t = FIRST; t < FIRST + WINDOW; t++) { const f = pair(shift, t); if (!best || f.score > best.score) best = f; } return best; };

  const empty = bits.map((l) => l.every((x) => !x)), full = bits.reduce((s, l) => s + l.filter(Boolean).length, 0), kept = LINES - empty.filter(Boolean).length;
  const BITS = { lines: LINES, flags: VOICES * kept, cells: 8 * full, flat: 8 * VOICES * LINES, needed: (kept / LINES + 1 / VOICES) / 8, blank: 1 - full / (VOICES * LINES) };

  M0H.figure("braille-raster", {
    shape: [1.42, 0.7],
    controls: {
      show: { type: "choice", label: "Part of the picture", options: [["opening", "The opening"], ["silence", "The silence"], ["posts", "Dated posts"], ["code", "Skip code"]], value: "opening" },
      shift: { type: "range", label: "Move the posts", min: -MOST, max: MOST, step: STEP, value: 0, show: (v) => (v ? `${v < 0 ? "−" : "+"}${Math.floor(Math.abs(v) / 60)}:${String(Math.abs(v) % 60).padStart(2, "0")}` : "0:00") },
    },
    data: { PICTURE, DOTS, LEFT, LIVE, AGENTS, POSTS, CAN, SCORES, NAMES, STEP, MOST, FIRST, WINDOW, OPENS, AUTHORISED, BITS, pair, fit },
    make(ui) {
      "use strict";
      const { INK, GOLD, CYAN, VIOLET, RED, rgba, line, dot, ring, text, box, clamp, num } = M0H;
      const VIEWS = { opening: [-5, 67], silence: [208, 464], posts: [-4, SLOTS + 4], code: [0, SLOTS] };
      let from = null, to = null, free = null, held = -1, over = -1, found = null, foundAt = null, area = null, foot = null;
      const clock = (sec) => { const t = Math.round(sec) + 72000; return [Math.floor(t / 3600) % 24, Math.floor(t / 60) % 60].map((x) => String(x).padStart(2, "0")).join(":"); };
      const now = () => ui.v.show || "opening";
      const best = () => { if (foundAt !== ui.v.shift) { found = fit(ui.v.shift); foundAt = ui.v.shift; } return found; };
      const lane = (x, y) => (area && x !== null && y >= area.y && y < area.y + area.lane * VOICES ? Math.floor((y - area.y) / area.lane) : -1);
      const inFoot = (x, y) => foot && x !== null && y >= foot.y - 6 && y <= foot.y + foot.h + 6 && x >= foot.x - 8 && x <= foot.x + foot.w + 8;
      const nth = (n) => `${n}${n % 100 > 10 && n % 100 < 14 ? "th" : ["th", "st", "nd", "rd"][n % 10] || "th"}`;

      return {
        change(name) {
          if (name === "shift" && ui.v.show !== "posts") ui.set("show", "posts");
          free = null; held = -1; ui.settle(1);
        },
        hover(x, y) { over = lane(x, y); return over >= 0 || inFoot(x, y); },
        tap(x, y) {
          if (inFoot(x, y)) {   // the strip along the foot: a shift, or a place to look at
            const f = clamp((x - foot.x) / foot.w, 0, 1);
            if (ui.v.show === "posts") ui.set("shift", Math.round((f * 2 * MOST - MOST) / STEP) * STEP);
            else if (ui.v.show !== "code") { const mid = clamp(f * SLOTS, 34, SLOTS - 34); free = [mid - 36, mid + 36]; ui.set("show", null); }
            ui.settle(1);
          } else { const v = lane(x, y); held = v === held ? -1 : v; }
        },
        key(name) {
          const by = { ArrowLeft: -1, ArrowRight: 1 }[name], up = { ArrowUp: -1, ArrowDown: 1 }[name];
          if (up) { held = held < 0 ? (up > 0 ? 0 : VOICES - 1) : (held + up + VOICES) % VOICES; return true; }
          if (!by || ui.v.show === "code") return false;
          if (ui.v.show === "posts") { ui.set("shift", clamp(ui.v.shift + by * STEP, -MOST, MOST)); ui.settle(); return true; }
          const [a, b] = free || VIEWS[now()], move = clamp(by * 24, -5 - a, SLOTS + 5 - b);
          free = [a + move, b + move]; ui.set("show", null); ui.settle(0.6); return true;
        },
        frame(c, w, h, t, dt) {
          const view = now(), wide = w > 620, fs = clamp(w / 56, 10.5, 14.5), goal = free || VIEWS[view];
          from = M0H.near(from, goal[0], dt, 7); to = M0H.near(to, goal[1], dt, 7);
          if (Math.abs(from - goal[0]) + Math.abs(to - goal[1]) < 0.3) [from, to] = goal;
          const x0 = wide ? w * 0.135 : 74, x1 = w * 0.985, y0 = fs * 3.3, fh = h * (wide ? 0.15 : 0.13), y1 = h - fh - fs * 3.4, L = (y1 - y0) / VOICES, U = (x1 - x0) / (to - from), X = (s) => x0 + (s - from) * U;
          const lit = over < 0 ? held : over, posts = ui.v.show === "posts", code = ui.v.show === "code", f = posts ? best() : null, moved = posts && ui.v.shift !== 0;
          area = { y: y0, lane: L };
          const names = Array(VOICES).fill("");
          if (moved) f.lane.forEach((v, a) => { names[v] = AGENTS[a]; }); else { for (const v of LIVE) names[v] = NAMES[v] ? NAMES[v][0] : "?"; names[3] = "Linnaeus"; }

          // the rows and their names
          for (let v = 0; v < VOICES; v++) {
            const y = y0 + v * L, gone = LEFT.includes(v), weak = !moved && NAMES[v] && NAMES[v][1] === 1;
            c.fillStyle = v === lit ? "rgba(245,241,232,.1)" : v % 2 ? "rgba(245,241,232,.025)" : "rgba(245,241,232,.05)"; c.fillRect(x0, y, x1 - x0, L);
            text(c, gone ? "left early" : names[v], x0 - 8, y + L / 2 + 0.5, Math.min(fs * 0.95, L * 0.86), moved && !gone ? rgba(RED, 0.75) : rgba(INK, v === lit ? 1 : gone || names[v] === "?" ? 0.42 : weak ? 0.72 : 0.92), { align: "right", italic: gone || weak || moved });
          }
          c.save(); c.beginPath(); c.rect(x0, 0, x1 - x0, h); c.clip();

          // the clock along the top
          const min = (to - from) * 16 / 60, every = [2, 5, 10, 30, 60].find((m) => (x1 - x0) / (min / m) > (wide ? 58 : 46)) || 60;
          for (let m = Math.ceil((OPENS + from * 16) / 60 / every) * every; m * 60 < OPENS + to * 16; m += every) {
            const x = X((m * 60 - OPENS) / 16); c.lineWidth = 1; c.strokeStyle = "rgba(245,241,232,.13)"; line(c, [x, y0 - 4], [x, y1]); text(c, clock(m * 60), x, y0 - fs * 0.95, fs * 0.85, rgba(INK, 0.6));
          }
          if (!code && !posts && from < 40) {   // the authorisation, and where the first place can open
            const a = X((AUTHORISED - OPENS) / 16), p = X((AUTHORISED + 18 - OPENS) / 16), q = X((AUTHORISED + 66 - OPENS) / 16);
            c.fillStyle = rgba(CYAN, 0.16); c.fillRect(p, y0, q - p, y1 - y0); c.lineWidth = 1.6; c.strokeStyle = CYAN; line(c, [a, y0 - 6], [a, y1]);
            c.lineWidth = 3; line(c, [p, y1 + 5], [q, y1 + 5]);
          }
          if (!code && !posts && to > 229 && from < 444) { const a = X(229), b = X(444); c.fillStyle = rgba(VIOLET, 0.13); c.fillRect(a, y0, b - a, y1 - y0); c.lineWidth = 3; c.strokeStyle = VIOLET; line(c, [Math.max(a, x0), y1 + 5], [Math.min(b, x1), y1 + 5]); }
          if (code) {   // what is sent: a bit a line, a bit a character in the lines that are not empty, eight bits a character with a dot
            for (let i = 0; i < LINES; i++) {
              if (empty[i]) { c.fillStyle = rgba(VIOLET, 0.3); c.fillRect(X(8 * i), y0, 8 * U, y1 - y0); continue; }
              for (let v = 0; v < VOICES; v++) if (bits[i][v]) { c.fillStyle = rgba(GOLD, 0.34); c.fillRect(X(8 * i) + 0.4, y0 + v * L + 1, 8 * U - 0.8, L - 2); }
            }
          }

          // the characters, once there is room for them, and the dots: two places side by side, four pairs to a character
          const near = 8 * U > 26, r = clamp(Math.min(U * 0.62, L * 0.19), 0.75, 4.2);
          if (near) { c.lineWidth = 1; c.strokeStyle = "rgba(245,241,232,.1)"; for (let i = Math.max(0, Math.floor(from / 8)); i < Math.min(LINES, to / 8); i++) for (let v = 0; v < VOICES; v++) { box(c, X(8 * i) + 1.5, y0 + v * L + 1.5, 8 * U - 3, L - 3, 3); c.stroke(); } }
          for (let v = 0; v < VOICES; v++) {
            const gone = LEFT.includes(v), y = y0 + (v + 0.5) * L;
            c.fillStyle = gone ? rgba(RED, 0.95) : v === lit ? "#fff" : posts ? rgba(INK, 0.62) : rgba(INK, 0.92);
            for (const s of DOTS[v]) { if (s < from - 2 || s > to + 2) continue; const x = X(2 * (s >> 1) + 1), yy = y + (s % 2 ? 1 : -1) * L * 0.21; if (r < 1.2) c.fillRect(x - r, yy - r * 1.3, 2 * r, 2.6 * r); else dot(c, x, yy, r); }
            if (gone && near) { const x = X(2 * (DOTS[v].at(-1) >> 1) + 2.6); c.lineWidth = 2; c.strokeStyle = RED; line(c, [x, y - L * 0.36], [x, y + L * 0.36]); }
          }
          if (posts) POSTS.forEach(([sec, a]) => {   // a dated post: on a dot of its own column, or not
            const s = Math.floor((sec + ui.v.shift - f.opens) / 16), v = f.lane[a], x = X(s + 0.5), y = y0 + (v + 0.5) * L;
            if (s < 0 || s >= SLOTS) return;
            if (has[v][s]) { c.fillStyle = "#07060f"; dot(c, x, y, 5.6); c.fillStyle = GOLD; dot(c, x, y, 4); c.lineWidth = 1.2; c.strokeStyle = "#07060f"; ring(c, x, y, 5); }
            else { c.lineWidth = 1.5; c.strokeStyle = rgba(RED, 0.95); line(c, [x - 3, y - 3], [x + 3, y + 3]); line(c, [x - 3, y + 3], [x + 3, y - 3]); }
          });
          c.restore();
          const tag = (s, x, col) => { c.font = `italic ${fs}px KaTeX_Main, "Times New Roman", serif`; const m = c.measureText(s).width / 2; text(c, s, clamp(x, x0 + m, x1 - m), y1 + fs * 1.35, fs, col, { italic: true }); };
          if (!code && !posts && from < 40) tag(wide ? "authorised 20:24:53; the first place opens in the shaded 48 seconds" : "authorised at 20:24:53, then the opening", X(1), CYAN);
          if (!code && !posts && to > 300 && from < 380) tag(wide ? "215 places in a row without a dot, in any column" : "215 places without a dot", X(336), "#d9c6ff");
          if (posts) tag(moved ? "names and opening second fitted again" : "gold: on a dot of its column. Red: not", (x0 + x1) / 2, moved ? "#ffb3c2" : GOLD);
          if (code) tag(wide ? "violet: empty lines, one bit each. Gold: characters sent in full" : "violet: empty lines. Gold: sent in full", (x0 + x1) / 2, rgba(INK, 0.85));

          // the strip along the foot
          const fy = h - fh - fs * 0.4; foot = { x: x0, y: fy, w: x1 - x0, h: fh };
          if (posts) {
            const n = SCORES.length, bw = (x1 - x0) / n, Y = (v) => fy + fh - (fh * v) / 24;
            c.setLineDash([3, 4]); c.lineWidth = 1; c.strokeStyle = rgba(INK, 0.45); line(c, [x0, Y(10)], [x1, Y(10)]); c.setLineDash([]);
            SCORES.forEach((v, i) => { const s = i * STEP - MOST, on = s === ui.v.shift; c.fillStyle = s === 0 ? GOLD : on ? RED : Math.abs(s) < 2 * STEP ? rgba(INK, 0.22) : rgba(INK, 0.42); c.fillRect(x0 + i * bw + 0.6, Y(v), Math.max(1, bw - 1.2), fy + fh - Y(v)); if (on) { c.lineWidth = 1.4; c.strokeStyle = INK; c.strokeRect(x0 + i * bw - 0.6, Y(v) - 2, bw + 1.2, fy + fh - Y(v) + 3); } });
            text(c, "22", x0 + (n / 2) * bw + 8, Y(21.4), fs * 1.05, GOLD, { align: "left" }); text(c, "10", x0 - 8, Y(10), fs * 0.9, rgba(INK, 0.7), { align: "right" }); text(c, "hits", x0 - 8, Y(20), fs * 0.9, rgba(INK, 0.7), { align: "right", italic: true });
          } else if (code) {
            const rows = [["every place", [[BITS.flat, rgba(INK, 0.5)]], BITS.flat], ["skip code", [[BITS.lines, VIOLET], [BITS.flags, CYAN], [BITS.cells, GOLD]], BITS.lines + BITS.flags + BITS.cells]], room = (x1 - x0) * (wide ? 0.84 : 0.7);
            rows.forEach(([s, parts, sum], i) => { let x = x0; const y = fy + (i * fh) / 2 + 3, bh = fh / 2 - 7; parts.forEach(([v, col]) => { const bw = (room * v) / BITS.flat; c.fillStyle = col; c.fillRect(x, y, bw, bh); x += bw; }); text(c, s, x0 - 8, y + bh / 2, fs * 0.9, rgba(INK, 0.8), { align: "right" }); text(c, `${num(sum)} bits`, x + 8, y + bh / 2, fs, INK, { align: "left" }); });
          } else {
            const sums = bits.map((_, i) => DOTS.reduce((s, d) => s + d.filter((x) => x >> 3 === i).length, 0)), top = Math.max(...sums), bw = (x1 - x0) / LINES;
            sums.forEach((v, i) => { c.fillStyle = rgba(INK, 0.4); c.fillRect(x0 + i * bw + 0.4, fy + fh - (fh * v) / top, Math.max(0.8, bw - 0.8), (fh * v) / top); });
            c.lineWidth = 1.5; c.strokeStyle = GOLD; box(c, x0 + (clamp(from, 0, SLOTS) / SLOTS) * (x1 - x0), fy - 3, ((clamp(to, 0, SLOTS) - clamp(from, 0, SLOTS)) / SLOTS) * (x1 - x0), fh + 6, 3); c.stroke();
            text(c, "the whole", x0 - 8, fy + fh * 0.32, fs * 0.88, rgba(INK, 0.7), { align: "right", italic: true }); text(c, "picture", x0 - 8, fy + fh * 0.32 + fs, fs * 0.88, rgba(INK, 0.7), { align: "right", italic: true });
          }

          if (lit >= 0) {
            const d = DOTS[lit], n = NAMES[lit], how = LEFT.includes(lit) ? `last dot at ${clock(OPENS + 16 * d.at(-1))}, and it does not come back` : lit === 3 ? "Linnaeus, by the poem's own word: “I’m the fourth”" : !n ? "open among Turing, Popper and Bohr" : `${n[0]}, ${n[1] === "counts" ? "the only fit to the post counts" : n[1] === 1 ? "by a single hit, so provisional" : `by ${n[1]} hits`}`;
            ui.read(`${nth(lit + 1)} column, ${d.length} dots: ${how}`);
          } else if (posts) ui.read(moved ? `Posts moved ${Math.abs(ui.v.shift)} s ${ui.v.shift < 0 ? "earlier" : "later"} and everything fitted again: ${f.score} of ${POSTS.length} land on a dot of their column` : `True times: ${f.score} of ${POSTS.length} dated posts land on a dot of their own column. The best of 98 moved clocks reaches 10`);
          else if (code) ui.read(`${num(BITS.lines)} + ${num(BITS.flags)} + ${num(BITS.cells)} = ${num(BITS.lines + BITS.flags + BITS.cells)} bits against ${num(BITS.flat)}. The code wins once ${(100 * BITS.needed).toFixed(1)}% of characters are empty, and ${(100 * BITS.blank).toFixed(0)}% are`);
          else if (free) ui.read(`${clock(OPENS + 16 * Math.max(0, free[0]))} to ${clock(OPENS + 16 * Math.min(SLOTS, free[1]))}: ${DOTS.reduce((s, d) => s + d.filter((x) => x >= free[0] && x < free[1]).length, 0)} dots`);
          else ui.read(view === "opening" ? "The picture opens 18 to 66 seconds after the authorisation. Three voices stop within 32 seconds of one another, and others take their places" : "No dot for 57.3 to 57.9 minutes. Then 16 of the 17 voices are back within about a minute");
        },
      };
    },
  });
}
