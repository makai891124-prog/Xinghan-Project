import RowCert
namespace Xinghan.Twelve
open Finset

theorem entry0 : Entry 1000000000000 666011504723 {1,733,739,751,821,541687,550483,554989,601793,606719,616571} := by
  apply row (F:={733,739,751,821}) prime666011504723
  · decide
  · decide
  · simp only [mem_insert,mem_singleton]
    rintro q (rfl|rfl|rfl|rfl)
    · exact prime733
    · exact prime739
    · exact prime751
    · exact prime821
  · decide
  · decide
  · decide
  · decide +kernel

theorem entry1 : Entry 1000000000000 409723134413 {1,733,739,751,1451,541687,550483,554989} := by
  apply row (F:={733,739,751,1451}) prime409723134413
  · decide
  · decide
  · simp only [mem_insert,mem_singleton]
    rintro q (rfl|rfl|rfl|rfl)
    · exact prime733
    · exact prime739
    · exact prime751
    · exact prime1451
  · decide
  · decide
  · decide
  · decide +kernel

theorem entry2 : Entry 1000000000000 367156286579 {1,733,739,821,1423,541687,601793,606719} := by
  apply row (F:={733,739,821,1423}) prime367156286579
  · decide
  · decide
  · simp only [mem_insert,mem_singleton]
    rintro q (rfl|rfl|rfl|rfl)
    · exact prime733
    · exact prime739
    · exact prime821
    · exact prime1423
  · decide
  · decide
  · decide
  · decide +kernel

theorem entry3 : Entry 1000000000000 356880069311 {1,733,751,821,1423,550483,601793,616571} := by
  apply row (F:={733,751,821,1423}) prime356880069311
  · decide
  · decide
  · simp only [mem_insert,mem_singleton]
    rintro q (rfl|rfl|rfl|rfl)
    · exact prime733
    · exact prime751
    · exact prime821
    · exact prime1423
  · decide
  · decide
  · decide
  · decide +kernel

theorem entry4 : Entry 1000000000000 362551289369 {1,739,751,821,1399,554989,606719,616571} := by
  apply row (F:={739,751,821,1399}) prime362551289369
  · decide
  · decide
  · simp only [mem_insert,mem_singleton]
    rintro q (rfl|rfl|rfl|rfl)
    · exact prime739
    · exact prime751
    · exact prime821
    · exact prime1399
  · decide
  · decide
  · decide
  · decide +kernel

theorem entry5 : Entry 1000000000000 499999965629 {1,733} := by
  apply row (F:={733,682128287}) prime499999965629
  · decide
  · decide
  · simp only [mem_insert,mem_singleton]
    rintro q (rfl|rfl)
    · exact prime733
    · exact prime682128287
  · decide
  · decide
  · decide
  · decide +kernel

theorem entry6 : Entry 1000000000000 499999782341 {1,739} := by
  apply row (F:={739,676590281}) prime499999782341
  · decide
  · decide
  · simp only [mem_insert,mem_singleton]
    rintro q (rfl|rfl)
    · exact prime739
    · exact prime676590281
  · decide
  · decide
  · decide
  · decide +kernel

theorem entry7 : Entry 1000000000000 499999938707 {1,751} := by
  apply row (F:={751,665779043}) prime499999938707
  · decide
  · decide
  · simp only [mem_insert,mem_singleton]
    rintro q (rfl|rfl)
    · exact prime751
    · exact prime665779043
  · decide
  · decide
  · decide
  · decide +kernel

theorem entry8 : Entry 1000000000000 499999694009 {1,821} := by
  apply row (F:={821,609013771}) prime499999694009
  · decide
  · decide
  · simp only [mem_insert,mem_singleton]
    rintro q (rfl|rfl)
    · exact prime821
    · exact prime609013771
  · decide
  · decide
  · decide
  · decide +kernel

theorem entry9 : Entry 1000000000000 499998699671 {1,1399} := by
  apply row (F:={1399,357399071}) prime499998699671
  · decide
  · decide
  · simp only [mem_insert,mem_singleton]
    rintro q (rfl|rfl)
    · exact prime1399
    · exact prime357399071
  · decide
  · decide
  · decide
  · decide +kernel

theorem entry10 : Entry 1000000000000 499999455479 {1,1423} := by
  apply row (F:={1423,351370727}) prime499999455479
  · decide
  · decide
  · simp only [mem_insert,mem_singleton]
    rintro q (rfl|rfl)
    · exact prime1423
    · exact prime351370727
  · decide
  · decide
  · decide
  · decide +kernel

theorem entry11 : Entry 1000000000000 499999566113 {1,1451} := by
  apply row (F:={1451,344590237}) prime499999566113
  · decide
  · decide
  · simp only [mem_insert,mem_singleton]
    rintro q (rfl|rfl)
    · exact prime1451
    · exact prime344590237
  · decide
  · decide
  · decide
  · decide +kernel

end Xinghan.Twelve
