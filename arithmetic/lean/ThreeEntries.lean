import PrimeReuse
namespace Xinghan.Twelve.New.Three
open Finset

theorem entry0 : Entry 60383803480 38645375789 {1,367,373,379,419,136891,139093,153773,141367,156287,158801} := by
  apply row (F:={367,373,379,419}) prime38645375789
  · decide
  · decide
  · simp only [mem_insert,mem_singleton]
    rintro q (rfl|rfl|rfl|rfl)
    · exact prime367
    · exact prime373
    · exact prime379
    · exact prime419
  · decide
  · decide
  · decide
  · decide +kernel

theorem entry1 : Entry 60383803480 20520147251 {1,373,379,419,673,141367,156287,158801} := by
  apply row (F:={373,379,419,673}) prime20520147251
  · decide
  · decide
  · simp only [mem_insert,mem_singleton]
    rintro q (rfl|rfl|rfl|rfl)
    · exact prime373
    · exact prime379
    · exact prime419
    · exact prime673
  · decide
  · decide
  · decide
  · decide +kernel

theorem entry2 : Entry 60383803480 21161385689 {1,367,379,419,673,139093,153773,158801} := by
  apply row (F:={367,379,419,673}) prime21161385689
  · decide
  · decide
  · simp only [mem_insert,mem_singleton]
    rintro q (rfl|rfl|rfl|rfl)
    · exact prime367
    · exact prime379
    · exact prime419
    · exact prime673
  · decide
  · decide
  · decide
  · decide +kernel

theorem entry3 : Entry 60383803480 21782321063 {1,367,373,419,673,136891,153773,156287} := by
  apply row (F:={367,373,419,673}) prime21782321063
  · decide
  · decide
  · simp only [mem_insert,mem_singleton]
    rintro q (rfl|rfl|rfl|rfl)
    · exact prime367
    · exact prime373
    · exact prime419
    · exact prime673
  · decide
  · decide
  · decide
  · decide +kernel

theorem entry4 : Entry 60383803480 20901838151 {1,367,373,379,761,136891,139093,141367} := by
  apply row (F:={367,373,379,761}) prime20901838151
  · decide
  · decide
  · simp only [mem_insert,mem_singleton]
    rintro q (rfl|rfl|rfl|rfl)
    · exact prime367
    · exact prime373
    · exact prime379
    · exact prime761
  · decide
  · decide
  · decide
  · decide +kernel

theorem entry5 : Entry 60383803480 30191807507 {1,367} := by
  apply row (F:={367,82267019}) prime30191807507
  · decide
  · decide
  · simp only [mem_insert,mem_singleton]
    rintro q (rfl|rfl)
    · exact prime367
    · exact prime82267019
  · decide
  · decide
  · decide
  · decide +kernel

theorem entry6 : Entry 60383803480 30191879099 {1,373} := by
  apply row (F:={373,80943497}) prime30191879099
  · decide
  · decide
  · simp only [mem_insert,mem_singleton]
    rintro q (rfl|rfl)
    · exact prime373
    · exact prime80943497
  · decide
  · decide
  · decide
  · decide +kernel

theorem entry7 : Entry 60383803480 30191794433 {1,379} := by
  apply row (F:={379,79662293}) prime30191794433
  · decide
  · decide
  · simp only [mem_insert,mem_singleton]
    rintro q (rfl|rfl)
    · exact prime379
    · exact prime79662293
  · decide
  · decide
  · decide
  · decide +kernel

theorem entry8 : Entry 60383803480 30191874809 {1,419} := by
  apply row (F:={419,72057109}) prime30191874809
  · decide
  · decide
  · simp only [mem_insert,mem_singleton]
    rintro q (rfl|rfl)
    · exact prime419
    · exact prime72057109
  · decide
  · decide
  · decide
  · decide +kernel

theorem entry9 : Entry 60383803480 30191347037 {1,673} := by
  apply row (F:={673,44862491}) prime30191347037
  · decide
  · decide
  · simp only [mem_insert,mem_singleton]
    rintro q (rfl|rfl)
    · exact prime673
    · exact prime44862491
  · decide
  · decide
  · decide
  · decide +kernel

theorem entry10 : Entry 60383803480 30191165327 {1,673} := by
  apply row (F:={673,44862761}) prime30191165327
  · decide
  · decide
  · simp only [mem_insert,mem_singleton]
    rintro q (rfl|rfl)
    · exact prime673
    · exact prime44862761
  · decide
  · decide
  · decide
  · decide +kernel

theorem entry11 : Entry 60383803480 30191899373 {1,761} := by
  apply row (F:={761,39673987}) prime30191899373
  · decide
  · decide
  · simp only [mem_insert,mem_singleton]
    rintro q (rfl|rfl)
    · exact prime761
    · exact prime39673987
  · decide
  · decide
  · decide
  · decide +kernel

def sample : Finset ℕ := {38645375789,20520147251,21161385689,21782321063,20901838151,30191807507,30191879099,30191794433,30191874809,30191347037,30191165327,30191899373}
theorem sample_card : sample.card = 12 := by decide +kernel
theorem members (p : ℕ) (hp : p ∈ sample) : p ∈ activeRows 60383803480 3 ∧ Even 60383803480 p := by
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

end Xinghan.Twelve.New.Three
