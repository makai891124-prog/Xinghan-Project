import Mathlib
namespace Xinghan.Twelve

theorem prime733 : Nat.Prime 733 := by
  norm_num

theorem prime739 : Nat.Prime 739 := by
  norm_num

theorem prime751 : Nat.Prime 751 := by
  norm_num

theorem prime821 : Nat.Prime 821 := by
  norm_num

theorem prime1399 : Nat.Prime 1399 := by
  primality (cert := .witnesses [
    .lucas { root := 13, primeFactors := [2, 3, 233] }])

theorem prime1423 : Nat.Prime 1423 := by
  primality (cert := .witnesses [
    .lucas { root := 3, primeFactors := [2, 3, 79] }])

theorem prime1451 : Nat.Prime 1451 := by
  primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 5, 29] }])

theorem prime344590237 : Nat.Prime 344590237 := by
  primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 3, 9571951] },
    .lucas { root := 3, primeFactors := [2, 3, 5, 89, 239] }])

theorem prime351370727 : Nat.Prime 351370727 := by
  primality (cert := .witnesses [
    .lucas { root := 5, primeFactors := [2, 7, 25097909] },
    .lucas { root := 2, primeFactors := [2, 11, 570407] },
    .lucas { root := 5, primeFactors := [2, 307, 929] }])

theorem prime357399071 : Nat.Prime 357399071 := by
  primality (cert := .witnesses [
    .lucas { root := 21, primeFactors := [2, 5, 7, 23, 221987] },
    .lucas { root := 2, primeFactors := [2, 17, 6529] },
    .lucas { root := 7, primeFactors := [2, 3, 17] }])

theorem prime609013771 : Nat.Prime 609013771 := by
  primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 3, 5, 20300459] },
    .lucas { root := 2, primeFactors := [2, 10150229] },
    .lucas { root := 3, primeFactors := [2, 11, 197, 1171] },
    .lucas { root := 2, primeFactors := [2, 3, 5, 13] }])

theorem prime665779043 : Nat.Prime 665779043 := by
  primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 29, 163, 70423] },
    .lucas { root := 5, primeFactors := [2, 3, 11, 97] }])

theorem prime676590281 : Nat.Prime 676590281 := by
  primality (cert := .witnesses [
    .lucas { root := 3, primeFactors := [2, 5, 73, 231709] },
    .lucas { root := 6, primeFactors := [2, 3, 19309] },
    .lucas { root := 6, primeFactors := [2, 3, 1609] },
    .lucas { root := 7, primeFactors := [2, 3, 67] }])

theorem prime682128287 : Nat.Prime 682128287 := by
  primality (cert := .witnesses [
    .lucas { root := 5, primeFactors := [2, 7, 1453, 33533] },
    .lucas { root := 2, primeFactors := [2, 3, 11] },
    .lucas { root := 2, primeFactors := [2, 83, 101] }])

theorem prime356880069311 : Nat.Prime 356880069311 := by
  primality (cert := .witnesses [
    .lucas { root := 29, primeFactors := [2, 5, 41453, 860927] },
    .lucas { root := 2, primeFactors := [2, 43, 241] },
    .lucas { root := 5, primeFactors := [2, 11, 39133] },
    .lucas { root := 5, primeFactors := [2, 3, 1087] },
    .lucas { root := 3, primeFactors := [2, 3, 181] }])

theorem prime362551289369 : Nat.Prime 362551289369 := by
  primality (cert := .witnesses [
    .lucas { root := 3, primeFactors := [2, 45318911171] },
    .lucas { root := 2, primeFactors := [2, 5, 13, 61, 5714869] },
    .lucas { root := 2, primeFactors := [2, 3, 89, 5351] },
    .lucas { root := 11, primeFactors := [2, 5, 107] }])

theorem prime367156286579 : Nat.Prime 367156286579 := by
  primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 2099, 87459811] },
    .lucas { root := 2, primeFactors := [2, 1049] },
    .lucas { root := 3, primeFactors := [2, 131] },
    .lucas { root := 12, primeFactors := [2, 3, 5, 2915327] },
    .lucas { root := 5, primeFactors := [2, 1457663] },
    .lucas { root := 5, primeFactors := [2, 728831] },
    .lucas { root := 11, primeFactors := [2, 5, 72883] },
    .lucas { root := 3, primeFactors := [2, 3, 4049] },
    .lucas { root := 3, primeFactors := [2, 11, 23] }])

theorem prime409723134413 : Nat.Prime 409723134413 := by
  primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 71, 359, 4018627] },
    .lucas { root := 3, primeFactors := [2, 3, 74419] },
    .lucas { root := 2, primeFactors := [2, 3, 79, 157] }])

theorem prime499998699671 : Nat.Prime 499998699671 := by
  primality (cert := .witnesses [
    .lucas { root := 7, primeFactors := [2, 5, 8969, 5574743] },
    .lucas { root := 3, primeFactors := [2, 19, 59] },
    .lucas { root := 5, primeFactors := [2, 17, 113, 1451] },
    .lucas { root := 2, primeFactors := [2, 5, 29] }])

theorem prime499999455479 : Nat.Prime 499999455479 := by
  primality (cert := .witnesses [
    .lucas { root := 47, primeFactors := [2, 59, 1229, 3447749] },
    .lucas { root := 2, primeFactors := [2, 307] },
    .lucas { root := 2, primeFactors := [2, 861937] },
    .lucas { root := 5, primeFactors := [2, 3, 17957] },
    .lucas { root := 2, primeFactors := [2, 67] }])

theorem prime499999566113 : Nat.Prime 499999566113 := by
  primality (cert := .witnesses [
    .lucas { root := 3, primeFactors := [2, 15624986441] },
    .lucas { root := 6, primeFactors := [2, 5, 7, 47, 1187309] },
    .lucas { root := 2, primeFactors := [2, 296827] },
    .lucas { root := 2, primeFactors := [2, 3, 61, 811] }])

theorem prime499999694009 : Nat.Prime 499999694009 := by
  primality (cert := .witnesses [
    .lucas { root := 3, primeFactors := [2, 41, 15601, 97711] },
    .lucas { root := 23, primeFactors := [2, 3, 5, 13] },
    .lucas { root := 11, primeFactors := [2, 3, 5, 3257] },
    .lucas { root := 3, primeFactors := [2, 11, 37] }])

theorem prime499999782341 : Nat.Prime 499999782341 := by
  primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 5, 24999989117] },
    .lucas { root := 2, primeFactors := [2, 127, 49212577] },
    .lucas { root := 5, primeFactors := [2, 3, 7, 79, 103] }])

theorem prime499999938707 : Nat.Prime 499999938707 := by
  primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 12073, 20707361] },
    .lucas { root := 7, primeFactors := [2, 3, 503] },
    .lucas { root := 3, primeFactors := [2, 5, 17, 23, 331] }])

theorem prime499999965629 : Nat.Prime 499999965629 := by
  primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 17, 61, 2153, 55987] },
    .lucas { root := 3, primeFactors := [2, 269] },
    .lucas { root := 2, primeFactors := [2, 3, 7, 31, 43] }])

theorem prime666011504723 : Nat.Prime 666011504723 := by
  primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 41, 857, 9477353] },
    .lucas { root := 3, primeFactors := [2, 19, 62351] },
    .lucas { root := 7, primeFactors := [2, 5, 29, 43] }])

end Xinghan.Twelve
