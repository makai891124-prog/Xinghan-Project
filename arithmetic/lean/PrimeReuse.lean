import RowCert
namespace Xinghan.Twelve.New

theorem prime367 : Nat.Prime 367 := by
  norm_num

theorem prime373 : Nat.Prime 373 := by
  norm_num

theorem prime379 : Nat.Prime 379 := by
  norm_num

theorem prime401 : Nat.Prime 401 := by
  norm_num

theorem prime409 : Nat.Prime 409 := by
  norm_num

theorem prime419 : Nat.Prime 419 := by
  norm_num

theorem prime433 : Nat.Prime 433 := by
  norm_num

theorem prime439 : Nat.Prime 439 := by
  norm_num

theorem prime673 : Nat.Prime 673 := by
  norm_num

theorem prime761 : Nat.Prime 761 := by
  norm_num

theorem prime773 : Nat.Prime 773 := by
  norm_num

theorem prime39673987 : Nat.Prime 39673987 := by
  primality (cert := .witnesses [
    .lucas { root := 3, primeFactors := [2, 3, 11, 31, 19391] },
    .lucas { root := 11, primeFactors := [2, 5, 7, 277] }])

theorem prime44862491 : Nat.Prime 44862491 := by
  primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 5, 17, 163, 1619] },
    .lucas { root := 2, primeFactors := [2, 809] }])

theorem prime44862761 : Nat.Prime 44862761 := by
  primality (cert := .witnesses [
    .lucas { root := 3, primeFactors := [2, 5, 43, 26083] },
    .lucas { root := 7, primeFactors := [2, 3, 7, 23] }])

theorem prime58587307 : Nat.Prime 58587307 := by
  primality (cert := .witnesses [
    .lucas { root := 5, primeFactors := [2, 3, 317, 30803] },
    .lucas { root := 2, primeFactors := [2, 15401] },
    .lucas { root := 6, primeFactors := [2, 5, 7, 11] }])

theorem prime58587367 : Nat.Prime 58587367 := by
  primality (cert := .witnesses [
    .lucas { root := 5, primeFactors := [2, 3, 29, 53, 6353] },
    .lucas { root := 3, primeFactors := [2, 397] }])

theorem prime58587377 : Nat.Prime 58587377 := by
  primality (cert := .witnesses [
    .lucas { root := 3, primeFactors := [2, 83, 157, 281] }])

theorem prime72057109 : Nat.Prime 72057109 := by
  primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 3, 6004759] },
    .lucas { root := 6, primeFactors := [2, 3, 1000793] },
    .lucas { root := 3, primeFactors := [2, 13, 9623] },
    .lucas { root := 5, primeFactors := [2, 17, 283] }])

theorem prime79662293 : Nat.Prime 79662293 := by
  primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 19915573] },
    .lucas { root := 2, primeFactors := [2, 3, 19, 113, 773] }])

theorem prime80943497 : Nat.Prime 80943497 := by
  primality (cert := .witnesses [
    .lucas { root := 3, primeFactors := [2, 19, 532523] },
    .lucas { root := 2, primeFactors := [2, 266261] },
    .lucas { root := 3, primeFactors := [2, 5, 13313] },
    .lucas { root := 3, primeFactors := [2, 13] }])

theorem prime82267019 : Nat.Prime 82267019 := by
  primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 41133509] },
    .lucas { root := 2, primeFactors := [2, 13, 791029] },
    .lucas { root := 6, primeFactors := [2, 3, 7, 43, 73] }])

theorem prime103161427 : Nat.Prime 103161427 := by
  primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 3, 53, 353, 919] }])

theorem prime104590883 : Nat.Prime 104590883 := by
  primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 11, 4754131] },
    .lucas { root := 2, primeFactors := [2, 3, 5, 37, 4283] },
    .lucas { root := 2, primeFactors := [2, 2141] },
    .lucas { root := 2, primeFactors := [2, 5, 107] }])

theorem prime110728609 : Nat.Prime 110728609 := by
  primality (cert := .witnesses [
    .lucas { root := 11, primeFactors := [2, 3, 577, 1999] },
    .lucas { root := 3, primeFactors := [2, 3, 37] }])

theorem prime112937441 : Nat.Prime 112937441 := by
  primality (cert := .witnesses [
    .lucas { root := 6, primeFactors := [2, 5, 7, 11, 89, 103] }])

theorem prime20520147251 : Nat.Prime 20520147251 := by
  primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 5, 19, 461, 9371] },
    .lucas { root := 2, primeFactors := [2, 5, 937] }])

theorem prime20901838151 : Nat.Prime 20901838151 := by
  primality (cert := .witnesses [
    .lucas { root := 31, primeFactors := [2, 5, 73, 5726531] },
    .lucas { root := 2, primeFactors := [2, 5, 572653] },
    .lucas { root := 2, primeFactors := [2, 3, 15907] },
    .lucas { root := 2, primeFactors := [2, 3, 11, 241] }])

theorem prime21161385689 : Nat.Prime 21161385689 := by
  primality (cert := .witnesses [
    .lucas { root := 3, primeFactors := [2, 1009, 2621579] },
    .lucas { root := 11, primeFactors := [2, 3, 7] },
    .lucas { root := 2, primeFactors := [2, 1310789] },
    .lucas { root := 2, primeFactors := [2, 67, 73] }])

theorem prime21782321063 : Nat.Prime 21782321063 := by
  primality (cert := .witnesses [
    .lucas { root := 5, primeFactors := [2, 10891160531] },
    .lucas { root := 2, primeFactors := [2, 5, 37, 131, 224699] },
    .lucas { root := 2, primeFactors := [2, 112349] },
    .lucas { root := 2, primeFactors := [2, 28087] },
    .lucas { root := 3, primeFactors := [2, 3, 31, 151] }])

theorem prime30191165327 : Nat.Prime 30191165327 := by
  primality (cert := .witnesses [
    .lucas { root := 7, primeFactors := [2, 7, 23, 41, 373, 6131] },
    .lucas { root := 2, primeFactors := [2, 5, 613] }])

theorem prime30191347037 : Nat.Prime 30191347037 := by
  primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 1483, 5089573] },
    .lucas { root := 2, primeFactors := [2, 3, 13, 19] },
    .lucas { root := 2, primeFactors := [2, 3, 37, 3821] },
    .lucas { root := 3, primeFactors := [2, 5, 191] }])

theorem prime30191794433 : Nat.Prime 30191794433 := by
  primality (cert := .witnesses [
    .lucas { root := 3, primeFactors := [2, 117936697] },
    .lucas { root := 10, primeFactors := [2, 3, 4914029] },
    .lucas { root := 2, primeFactors := [2, 7, 223, 787] }])

theorem prime30191807507 : Nat.Prime 30191807507 := by
  primality (cert := .witnesses [
    .lucas { root := 5, primeFactors := [2, 7, 2699, 799021] },
    .lucas { root := 2, primeFactors := [2, 19, 71] },
    .lucas { root := 6, primeFactors := [2, 3, 5, 23, 193] }])

theorem prime30191874809 : Nat.Prime 30191874809 := by
  primality (cert := .witnesses [
    .lucas { root := 3, primeFactors := [2, 60497, 62383] },
    .lucas { root := 3, primeFactors := [2, 19, 199] },
    .lucas { root := 5, primeFactors := [2, 3, 37, 281] }])

theorem prime30191879099 : Nat.Prime 30191879099 := by
  primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 2377, 6350837] },
    .lucas { root := 5, primeFactors := [2, 3, 11] },
    .lucas { root := 2, primeFactors := [2, 1587709] },
    .lucas { root := 10, primeFactors := [2, 3, 61, 241] }])

theorem prime30191899373 : Nat.Prime 30191899373 := by
  primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 59, 1237, 103421] },
    .lucas { root := 2, primeFactors := [2, 3, 103] },
    .lucas { root := 10, primeFactors := [2, 5, 5171] },
    .lucas { root := 2, primeFactors := [2, 5, 11, 47] }])

theorem prime30478369561 : Nat.Prime 30478369561 := by
  primality (cert := .witnesses [
    .lucas { root := 11, primeFactors := [2, 3, 5, 253986413] },
    .lucas { root := 2, primeFactors := [2, 971, 65393] },
    .lucas { root := 3, primeFactors := [2, 61, 67] }])

theorem prime31653867569 : Nat.Prime 31653867569 := by
  primality (cert := .witnesses [
    .lucas { root := 6, primeFactors := [2, 47, 42092909] },
    .lucas { root := 2, primeFactors := [2, 11, 13, 73589] },
    .lucas { root := 2, primeFactors := [2, 18397] },
    .lucas { root := 6, primeFactors := [2, 3, 7, 73] }])

theorem prime34919743097 : Nat.Prime 34919743097 := by
  primality (cert := .witnesses [
    .lucas { root := 3, primeFactors := [2, 7, 89, 103, 68023] },
    .lucas { root := 3, primeFactors := [2, 3, 3779] },
    .lucas { root := 2, primeFactors := [2, 1889] },
    .lucas { root := 3, primeFactors := [2, 59] }])

theorem prime35680416839 : Nat.Prime 35680416839 := by
  primality (cert := .witnesses [
    .lucas { root := 7, primeFactors := [2, 11, 147439739] },
    .lucas { root := 2, primeFactors := [2, 73719869] },
    .lucas { root := 2, primeFactors := [2, 71, 259577] },
    .lucas { root := 3, primeFactors := [2, 71, 457] }])

theorem prime38645375789 : Nat.Prime 38645375789 := by
  primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 79, 109, 113, 9929] },
    .lucas { root := 3, primeFactors := [2, 17, 73] }])

theorem prime45287662799 : Nat.Prime 45287662799 := by
  primality (cert := .witnesses [
    .lucas { root := 11, primeFactors := [2, 7, 857, 3774601] },
    .lucas { root := 7, primeFactors := [2, 3, 5, 233] }])

theorem prime45287670529 : Nat.Prime 45287670529 := by
  primality (cert := .witnesses [
    .lucas { root := 11, primeFactors := [2, 3, 19656107] },
    .lucas { root := 2, primeFactors := [2, 9828053] },
    .lucas { root := 3, primeFactors := [2, 13, 331, 571] }])

theorem prime45287704139 : Nat.Prime 45287704139 := by
  primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 16087, 1407587] },
    .lucas { root := 5, primeFactors := [2, 3, 7, 383] },
    .lucas { root := 2, primeFactors := [2, 31, 73, 311] }])

theorem prime45287716909 : Nat.Prime 45287716909 := by
  primality (cert := .witnesses [
    .lucas { root := 6, primeFactors := [2, 3, 7, 539139487] },
    .lucas { root := 3, primeFactors := [2, 3, 67, 1341143] },
    .lucas { root := 5, primeFactors := [2, 11, 60961] },
    .lucas { root := 7, primeFactors := [2, 3, 5, 127] }])

theorem prime45287791379 : Nat.Prime 45287791379 := by
  primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 79, 286631591] },
    .lucas { root := 7, primeFactors := [2, 5, 7, 173, 23669] },
    .lucas { root := 2, primeFactors := [2, 61, 97] }])

theorem prime45287838767 : Nat.Prime 45287838767 := by
  primality (cert := .witnesses [
    .lucas { root := 5, primeFactors := [2, 281, 80583343] },
    .lucas { root := 3, primeFactors := [2, 3, 7, 274093] },
    .lucas { root := 2, primeFactors := [2, 3, 7, 13, 251] }])

theorem prime45287852881 : Nat.Prime 45287852881 := by
  primality (cert := .witnesses [
    .lucas { root := 7, primeFactors := [2, 3, 5, 31, 6087077] },
    .lucas { root := 2, primeFactors := [2, 1521769] },
    .lucas { root := 11, primeFactors := [2, 3, 163, 389] }])

theorem prime59399726437 : Nat.Prime 59399726437 := by
  primality (cert := .witnesses [
    .lucas { root := 2, primeFactors := [2, 3, 183332489] },
    .lucas { root := 3, primeFactors := [2, 17, 1348033] },
    .lucas { root := 5, primeFactors := [2, 3, 7, 17, 59] }])

end Xinghan.Twelve.New
