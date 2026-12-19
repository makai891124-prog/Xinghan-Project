import PrimeReuse
namespace Xinghan.Twelve.New.Four
open Finset

theorem entry0 : Entry 90575705220 59399726437 {1,401,409,433,439,164009,173633,176039,177097,179551,190087} := by
  apply row (F:={401,409,433,439}) prime59399726437
  · decide
  · decide
  · simp only [mem_insert,mem_singleton]
    rintro q (rfl|rfl|rfl|rfl)
    · exact prime401
    · exact prime409
    · exact prime433
    · exact prime439
  · decide
  · decide
  · decide
  · decide +kernel

theorem entry1 : Entry 90575705220 30478369561 {1,409,433,439,773,177097,179551,190087} := by
  apply row (F:={409,433,439,773}) prime30478369561
  · decide
  · decide
  · simp only [mem_insert,mem_singleton]
    rintro q (rfl|rfl|rfl|rfl)
    · exact prime409
    · exact prime433
    · exact prime439
    · exact prime773
  · decide
  · decide
  · decide
  · decide +kernel

theorem entry2 : Entry 90575705220 31653867569 {1,401,433,439,773,173633,176039,190087} := by
  apply row (F:={401,433,439,773}) prime31653867569
  · decide
  · decide
  · simp only [mem_insert,mem_singleton]
    rintro q (rfl|rfl|rfl|rfl)
    · exact prime401
    · exact prime433
    · exact prime439
    · exact prime773
  · decide
  · decide
  · decide
  · decide +kernel

theorem entry3 : Entry 90575705220 34919743097 {1,401,409,439,773,164009,176039,179551} := by
  apply row (F:={401,409,439,773}) prime34919743097
  · decide
  · decide
  · simp only [mem_insert,mem_singleton]
    rintro q (rfl|rfl|rfl|rfl)
    · exact prime401
    · exact prime409
    · exact prime439
    · exact prime773
  · decide
  · decide
  · decide
  · decide +kernel

theorem entry4 : Entry 90575705220 35680416839 {1,401,409,433,773,164009,173633,177097} := by
  apply row (F:={401,409,433,773}) prime35680416839
  · decide
  · decide
  · simp only [mem_insert,mem_singleton]
    rintro q (rfl|rfl|rfl|rfl)
    · exact prime401
    · exact prime409
    · exact prime433
    · exact prime773
  · decide
  · decide
  · decide
  · decide +kernel

theorem entry5 : Entry 90575705220 45287791379 {1,401} := by
  apply row (F:={401,112937441}) prime45287791379
  · decide
  · decide
  · simp only [mem_insert,mem_singleton]
    rintro q (rfl|rfl)
    · exact prime401
    · exact prime112937441
  · decide
  · decide
  · decide
  · decide +kernel

theorem entry6 : Entry 90575705220 45287704139 {1,409} := by
  apply row (F:={409,110728609}) prime45287704139
  · decide
  · decide
  · simp only [mem_insert,mem_singleton]
    rintro q (rfl|rfl)
    · exact prime409
    · exact prime110728609
  · decide
  · decide
  · decide
  · decide +kernel

theorem entry7 : Entry 90575705220 45287852881 {1,433} := by
  apply row (F:={433,104590883}) prime45287852881
  · decide
  · decide
  · simp only [mem_insert,mem_singleton]
    rintro q (rfl|rfl)
    · exact prime433
    · exact prime104590883
  · decide
  · decide
  · decide
  · decide +kernel

theorem entry8 : Entry 90575705220 45287838767 {1,439} := by
  apply row (F:={439,103161427}) prime45287838767
  · decide
  · decide
  · simp only [mem_insert,mem_singleton]
    rintro q (rfl|rfl)
    · exact prime439
    · exact prime103161427
  · decide
  · decide
  · decide
  · decide +kernel

theorem entry9 : Entry 90575705220 45287716909 {1,773} := by
  apply row (F:={773,58587307}) prime45287716909
  · decide
  · decide
  · simp only [mem_insert,mem_singleton]
    rintro q (rfl|rfl)
    · exact prime773
    · exact prime58587307
  · decide
  · decide
  · decide
  · decide +kernel

theorem entry10 : Entry 90575705220 45287670529 {1,773} := by
  apply row (F:={773,58587367}) prime45287670529
  · decide
  · decide
  · simp only [mem_insert,mem_singleton]
    rintro q (rfl|rfl)
    · exact prime773
    · exact prime58587367
  · decide
  · decide
  · decide
  · decide +kernel

theorem entry11 : Entry 90575705220 45287662799 {1,773} := by
  apply row (F:={773,58587377}) prime45287662799
  · decide
  · decide
  · simp only [mem_insert,mem_singleton]
    rintro q (rfl|rfl)
    · exact prime773
    · exact prime58587377
  · decide
  · decide
  · decide
  · decide +kernel

def sample : Finset ℕ := {59399726437,30478369561,31653867569,34919743097,35680416839,45287791379,45287704139,45287852881,45287838767,45287716909,45287670529,45287662799}
theorem sample_card : sample.card = 12 := by decide +kernel
theorem members (p : ℕ) (hp : p ∈ sample) : p ∈ activeRows 90575705220 3 ∧ Even 90575705220 p := by
  simp only [sample,mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact entry0.1
  · exact entry1.1
  · exact entry2.1
  · exact entry3.1
  · exact entry4.1
  · exact entry5.1
  · exact entry6.1
  · exact entry7.1
  · exact entry8.1
  · exact entry9.1
  · exact entry10.1
  · exact entry11.1

end Xinghan.Twelve.New.Four
