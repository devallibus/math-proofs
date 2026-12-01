-- Credit: @devallibus
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# DeVallibusF5_370 (N = 370, General Cubic): Auto-Compiled Lean 4.33.1 Quotient Certificate

Automatically discovered and formally compiled by `de-vallibus-compiler` (`-- Credit: @devallibus`).
- Forbidden cycle lengths: `{4,8,16,32}` (`dyadic4_f5`)
- Construction: base `tutte_8cage` (`B = 30`) inflated with `[G15_2, G7_0, G15_0, G15_2, G7_0, G15_0, G15_2, G7_0, G15_0, G15_2, G7_0, G15_0, G15_2, G7_0, G15_0, G15_2, G7_0, G15_0, G15_2, G7_0, G15_0, G15_2, G7_0, G15_0, G15_2, G7_0, G15_0, G15_2, G7_0, G15_0]`
- Graph invariants: `V = 370`, `E = 555`, `kappa = 3`, `|Aut| = 5`, `min_crossing_cycle = 33`
- Guarantees: zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only.
-/

namespace DeVallibusF5_370

open SimpleGraph Finset

set_option maxRecDepth 4096

/-! ## Section 1. Explicit Rotation System and Graph Definition -/

def rotTriple (u : Fin 370) : Fin 370 × Fin 370 × Fin 370 :=
  if u.val < 185 then
    if u.val < 92 then
      if u.val < 46 then
        if u.val < 23 then
          if u.val < 11 then
            if u.val < 5 then
              if u.val < 2 then
                if u.val < 1 then (⟨2, by decide⟩, ⟨9, by decide⟩, ⟨215, by decide⟩) else (⟨3, by decide⟩, ⟨6, by decide⟩, ⟨355, by decide⟩)
              else
                if u.val < 3 then
                  (⟨0, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩)
                else
                  if u.val < 4 then (⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩) else (⟨2, by decide⟩, ⟨3, by decide⟩, ⟨7, by decide⟩)
            else
              if u.val < 8 then
                if u.val < 6 then
                  (⟨6, by decide⟩, ⟨7, by decide⟩, ⟨12, by decide⟩)
                else
                  if u.val < 7 then (⟨1, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩) else (⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩)
              else
                if u.val < 9 then
                  (⟨10, by decide⟩, ⟨13, by decide⟩, ⟨16, by decide⟩)
                else
                  if u.val < 10 then (⟨0, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩) else (⟨8, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩)
          else
            if u.val < 17 then
              if u.val < 14 then
                if u.val < 12 then
                  (⟨9, by decide⟩, ⟨10, by decide⟩, ⟨14, by decide⟩)
                else
                  if u.val < 13 then (⟨5, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩) else (⟨8, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩)
              else
                if u.val < 15 then
                  (⟨11, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩)
                else
                  if u.val < 16 then (⟨17, by decide⟩, ⟨20, by decide⟩, ⟨23, by decide⟩) else (⟨8, by decide⟩, ⟨17, by decide⟩, ⟨18, by decide⟩)
            else
              if u.val < 20 then
                if u.val < 18 then
                  (⟨15, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩)
                else
                  if u.val < 19 then (⟨16, by decide⟩, ⟨17, by decide⟩, ⟨21, by decide⟩) else (⟨20, by decide⟩, ⟨21, by decide⟩, ⟨278, by decide⟩)
              else
                if u.val < 21 then
                  (⟨15, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩)
                else
                  if u.val < 22 then (⟨18, by decide⟩, ⟨19, by decide⟩, ⟨20, by decide⟩) else (⟨24, by decide⟩, ⟨31, by decide⟩, ⟨38, by decide⟩)
        else
          if u.val < 34 then
            if u.val < 28 then
              if u.val < 25 then
                if u.val < 24 then (⟨15, by decide⟩, ⟨25, by decide⟩, ⟨28, by decide⟩) else (⟨22, by decide⟩, ⟨25, by decide⟩, ⟨26, by decide⟩)
              else
                if u.val < 26 then
                  (⟨23, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩)
                else
                  if u.val < 27 then (⟨24, by decide⟩, ⟨25, by decide⟩, ⟨29, by decide⟩) else (⟨28, by decide⟩, ⟨29, by decide⟩, ⟨34, by decide⟩)
            else
              if u.val < 31 then
                if u.val < 29 then
                  (⟨23, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩)
                else
                  if u.val < 30 then (⟨26, by decide⟩, ⟨27, by decide⟩, ⟨28, by decide⟩) else (⟨32, by decide⟩, ⟨35, by decide⟩, ⟨111, by decide⟩)
              else
                if u.val < 32 then
                  (⟨22, by decide⟩, ⟨32, by decide⟩, ⟨33, by decide⟩)
                else
                  if u.val < 33 then (⟨30, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩) else (⟨31, by decide⟩, ⟨32, by decide⟩, ⟨36, by decide⟩)
          else
            if u.val < 40 then
              if u.val < 37 then
                if u.val < 35 then
                  (⟨27, by decide⟩, ⟨35, by decide⟩, ⟨36, by decide⟩)
                else
                  if u.val < 36 then (⟨30, by decide⟩, ⟨34, by decide⟩, ⟨36, by decide⟩) else (⟨33, by decide⟩, ⟨34, by decide⟩, ⟨35, by decide⟩)
              else
                if u.val < 38 then
                  (⟨39, by decide⟩, ⟨46, by decide⟩, ⟨326, by decide⟩)
                else
                  if u.val < 39 then (⟨22, by decide⟩, ⟨40, by decide⟩, ⟨43, by decide⟩) else (⟨37, by decide⟩, ⟨40, by decide⟩, ⟨41, by decide⟩)
            else
              if u.val < 43 then
                if u.val < 41 then
                  (⟨38, by decide⟩, ⟨39, by decide⟩, ⟨41, by decide⟩)
                else
                  if u.val < 42 then (⟨39, by decide⟩, ⟨40, by decide⟩, ⟨44, by decide⟩) else (⟨43, by decide⟩, ⟨44, by decide⟩, ⟨49, by decide⟩)
              else
                if u.val < 44 then
                  (⟨38, by decide⟩, ⟨42, by decide⟩, ⟨44, by decide⟩)
                else
                  if u.val < 45 then (⟨41, by decide⟩, ⟨42, by decide⟩, ⟨43, by decide⟩) else (⟨47, by decide⟩, ⟨50, by decide⟩, ⟨53, by decide⟩)
      else
        if u.val < 69 then
          if u.val < 57 then
            if u.val < 51 then
              if u.val < 48 then
                if u.val < 47 then (⟨37, by decide⟩, ⟨47, by decide⟩, ⟨48, by decide⟩) else (⟨45, by decide⟩, ⟨46, by decide⟩, ⟨48, by decide⟩)
              else
                if u.val < 49 then
                  (⟨46, by decide⟩, ⟨47, by decide⟩, ⟨51, by decide⟩)
                else
                  if u.val < 50 then (⟨42, by decide⟩, ⟨50, by decide⟩, ⟨51, by decide⟩) else (⟨45, by decide⟩, ⟨49, by decide⟩, ⟨51, by decide⟩)
            else
              if u.val < 54 then
                if u.val < 52 then
                  (⟨48, by decide⟩, ⟨49, by decide⟩, ⟨50, by decide⟩)
                else
                  if u.val < 53 then (⟨54, by decide⟩, ⟨57, by decide⟩, ⟨60, by decide⟩) else (⟨45, by decide⟩, ⟨54, by decide⟩, ⟨55, by decide⟩)
              else
                if u.val < 55 then
                  (⟨52, by decide⟩, ⟨53, by decide⟩, ⟨55, by decide⟩)
                else
                  if u.val < 56 then (⟨53, by decide⟩, ⟨54, by decide⟩, ⟨58, by decide⟩) else (⟨57, by decide⟩, ⟨58, by decide⟩, ⟨167, by decide⟩)
          else
            if u.val < 63 then
              if u.val < 60 then
                if u.val < 58 then
                  (⟨52, by decide⟩, ⟨56, by decide⟩, ⟨58, by decide⟩)
                else
                  if u.val < 59 then (⟨55, by decide⟩, ⟨56, by decide⟩, ⟨57, by decide⟩) else (⟨61, by decide⟩, ⟨68, by decide⟩, ⟨75, by decide⟩)
              else
                if u.val < 61 then
                  (⟨52, by decide⟩, ⟨62, by decide⟩, ⟨65, by decide⟩)
                else
                  if u.val < 62 then (⟨59, by decide⟩, ⟨62, by decide⟩, ⟨63, by decide⟩) else (⟨60, by decide⟩, ⟨61, by decide⟩, ⟨63, by decide⟩)
            else
              if u.val < 66 then
                if u.val < 64 then
                  (⟨61, by decide⟩, ⟨62, by decide⟩, ⟨66, by decide⟩)
                else
                  if u.val < 65 then (⟨65, by decide⟩, ⟨66, by decide⟩, ⟨71, by decide⟩) else (⟨60, by decide⟩, ⟨64, by decide⟩, ⟨66, by decide⟩)
              else
                if u.val < 67 then
                  (⟨63, by decide⟩, ⟨64, by decide⟩, ⟨65, by decide⟩)
                else
                  if u.val < 68 then (⟨69, by decide⟩, ⟨72, by decide⟩, ⟨222, by decide⟩) else (⟨59, by decide⟩, ⟨69, by decide⟩, ⟨70, by decide⟩)
        else
          if u.val < 80 then
            if u.val < 74 then
              if u.val < 71 then
                if u.val < 70 then (⟨67, by decide⟩, ⟨68, by decide⟩, ⟨70, by decide⟩) else (⟨68, by decide⟩, ⟨69, by decide⟩, ⟨73, by decide⟩)
              else
                if u.val < 72 then
                  (⟨64, by decide⟩, ⟨72, by decide⟩, ⟨73, by decide⟩)
                else
                  if u.val < 73 then (⟨67, by decide⟩, ⟨71, by decide⟩, ⟨73, by decide⟩) else (⟨70, by decide⟩, ⟨71, by decide⟩, ⟨72, by decide⟩)
            else
              if u.val < 77 then
                if u.val < 75 then
                  (⟨76, by decide⟩, ⟨83, by decide⟩, ⟨289, by decide⟩)
                else
                  if u.val < 76 then (⟨59, by decide⟩, ⟨77, by decide⟩, ⟨80, by decide⟩) else (⟨74, by decide⟩, ⟨77, by decide⟩, ⟨78, by decide⟩)
              else
                if u.val < 78 then
                  (⟨75, by decide⟩, ⟨76, by decide⟩, ⟨78, by decide⟩)
                else
                  if u.val < 79 then (⟨76, by decide⟩, ⟨77, by decide⟩, ⟨81, by decide⟩) else (⟨80, by decide⟩, ⟨81, by decide⟩, ⟨86, by decide⟩)
          else
            if u.val < 86 then
              if u.val < 83 then
                if u.val < 81 then
                  (⟨75, by decide⟩, ⟨79, by decide⟩, ⟨81, by decide⟩)
                else
                  if u.val < 82 then (⟨78, by decide⟩, ⟨79, by decide⟩, ⟨80, by decide⟩) else (⟨84, by decide⟩, ⟨87, by decide⟩, ⟨90, by decide⟩)
              else
                if u.val < 84 then
                  (⟨74, by decide⟩, ⟨84, by decide⟩, ⟨85, by decide⟩)
                else
                  if u.val < 85 then (⟨82, by decide⟩, ⟨83, by decide⟩, ⟨85, by decide⟩) else (⟨83, by decide⟩, ⟨84, by decide⟩, ⟨88, by decide⟩)
            else
              if u.val < 89 then
                if u.val < 87 then
                  (⟨79, by decide⟩, ⟨87, by decide⟩, ⟨88, by decide⟩)
                else
                  if u.val < 88 then (⟨82, by decide⟩, ⟨86, by decide⟩, ⟨88, by decide⟩) else (⟨85, by decide⟩, ⟨86, by decide⟩, ⟨87, by decide⟩)
              else
                if u.val < 90 then
                  (⟨91, by decide⟩, ⟨94, by decide⟩, ⟨97, by decide⟩)
                else
                  if u.val < 91 then (⟨82, by decide⟩, ⟨91, by decide⟩, ⟨92, by decide⟩) else (⟨89, by decide⟩, ⟨90, by decide⟩, ⟨92, by decide⟩)
    else
      if u.val < 138 then
        if u.val < 115 then
          if u.val < 103 then
            if u.val < 97 then
              if u.val < 94 then
                if u.val < 93 then (⟨90, by decide⟩, ⟨91, by decide⟩, ⟨95, by decide⟩) else (⟨94, by decide⟩, ⟨95, by decide⟩, ⟨352, by decide⟩)
              else
                if u.val < 95 then
                  (⟨89, by decide⟩, ⟨93, by decide⟩, ⟨95, by decide⟩)
                else
                  if u.val < 96 then (⟨92, by decide⟩, ⟨93, by decide⟩, ⟨94, by decide⟩) else (⟨98, by decide⟩, ⟨105, by decide⟩, ⟨112, by decide⟩)
            else
              if u.val < 100 then
                if u.val < 98 then
                  (⟨89, by decide⟩, ⟨99, by decide⟩, ⟨102, by decide⟩)
                else
                  if u.val < 99 then (⟨96, by decide⟩, ⟨99, by decide⟩, ⟨100, by decide⟩) else (⟨97, by decide⟩, ⟨98, by decide⟩, ⟨100, by decide⟩)
              else
                if u.val < 101 then
                  (⟨98, by decide⟩, ⟨99, by decide⟩, ⟨103, by decide⟩)
                else
                  if u.val < 102 then (⟨102, by decide⟩, ⟨103, by decide⟩, ⟨108, by decide⟩) else (⟨97, by decide⟩, ⟨101, by decide⟩, ⟨103, by decide⟩)
          else
            if u.val < 109 then
              if u.val < 106 then
                if u.val < 104 then
                  (⟨100, by decide⟩, ⟨101, by decide⟩, ⟨102, by decide⟩)
                else
                  if u.val < 105 then (⟨106, by decide⟩, ⟨109, by decide⟩, ⟨185, by decide⟩) else (⟨96, by decide⟩, ⟨106, by decide⟩, ⟨107, by decide⟩)
              else
                if u.val < 107 then
                  (⟨104, by decide⟩, ⟨105, by decide⟩, ⟨107, by decide⟩)
                else
                  if u.val < 108 then (⟨105, by decide⟩, ⟨106, by decide⟩, ⟨110, by decide⟩) else (⟨101, by decide⟩, ⟨109, by decide⟩, ⟨110, by decide⟩)
            else
              if u.val < 112 then
                if u.val < 110 then
                  (⟨104, by decide⟩, ⟨108, by decide⟩, ⟨110, by decide⟩)
                else
                  if u.val < 111 then (⟨107, by decide⟩, ⟨108, by decide⟩, ⟨109, by decide⟩) else (⟨30, by decide⟩, ⟨113, by decide⟩, ⟨120, by decide⟩)
              else
                if u.val < 113 then
                  (⟨96, by decide⟩, ⟨114, by decide⟩, ⟨117, by decide⟩)
                else
                  if u.val < 114 then (⟨111, by decide⟩, ⟨114, by decide⟩, ⟨115, by decide⟩) else (⟨112, by decide⟩, ⟨113, by decide⟩, ⟨115, by decide⟩)
        else
          if u.val < 126 then
            if u.val < 120 then
              if u.val < 117 then
                if u.val < 116 then (⟨113, by decide⟩, ⟨114, by decide⟩, ⟨118, by decide⟩) else (⟨117, by decide⟩, ⟨118, by decide⟩, ⟨123, by decide⟩)
              else
                if u.val < 118 then
                  (⟨112, by decide⟩, ⟨116, by decide⟩, ⟨118, by decide⟩)
                else
                  if u.val < 119 then (⟨115, by decide⟩, ⟨116, by decide⟩, ⟨117, by decide⟩) else (⟨121, by decide⟩, ⟨124, by decide⟩, ⟨127, by decide⟩)
            else
              if u.val < 123 then
                if u.val < 121 then
                  (⟨111, by decide⟩, ⟨121, by decide⟩, ⟨122, by decide⟩)
                else
                  if u.val < 122 then (⟨119, by decide⟩, ⟨120, by decide⟩, ⟨122, by decide⟩) else (⟨120, by decide⟩, ⟨121, by decide⟩, ⟨125, by decide⟩)
              else
                if u.val < 124 then
                  (⟨116, by decide⟩, ⟨124, by decide⟩, ⟨125, by decide⟩)
                else
                  if u.val < 125 then (⟨119, by decide⟩, ⟨123, by decide⟩, ⟨125, by decide⟩) else (⟨122, by decide⟩, ⟨123, by decide⟩, ⟨124, by decide⟩)
          else
            if u.val < 132 then
              if u.val < 129 then
                if u.val < 127 then
                  (⟨128, by decide⟩, ⟨131, by decide⟩, ⟨134, by decide⟩)
                else
                  if u.val < 128 then (⟨119, by decide⟩, ⟨128, by decide⟩, ⟨129, by decide⟩) else (⟨126, by decide⟩, ⟨127, by decide⟩, ⟨129, by decide⟩)
              else
                if u.val < 130 then
                  (⟨127, by decide⟩, ⟨128, by decide⟩, ⟨132, by decide⟩)
                else
                  if u.val < 131 then (⟨131, by decide⟩, ⟨132, by decide⟩, ⟨241, by decide⟩) else (⟨126, by decide⟩, ⟨130, by decide⟩, ⟨132, by decide⟩)
            else
              if u.val < 135 then
                if u.val < 133 then
                  (⟨129, by decide⟩, ⟨130, by decide⟩, ⟨131, by decide⟩)
                else
                  if u.val < 134 then (⟨135, by decide⟩, ⟨142, by decide⟩, ⟨149, by decide⟩) else (⟨126, by decide⟩, ⟨136, by decide⟩, ⟨139, by decide⟩)
              else
                if u.val < 136 then
                  (⟨133, by decide⟩, ⟨136, by decide⟩, ⟨137, by decide⟩)
                else
                  if u.val < 137 then (⟨134, by decide⟩, ⟨135, by decide⟩, ⟨137, by decide⟩) else (⟨135, by decide⟩, ⟨136, by decide⟩, ⟨140, by decide⟩)
      else
        if u.val < 161 then
          if u.val < 149 then
            if u.val < 143 then
              if u.val < 140 then
                if u.val < 139 then (⟨139, by decide⟩, ⟨140, by decide⟩, ⟨145, by decide⟩) else (⟨134, by decide⟩, ⟨138, by decide⟩, ⟨140, by decide⟩)
              else
                if u.val < 141 then
                  (⟨137, by decide⟩, ⟨138, by decide⟩, ⟨139, by decide⟩)
                else
                  if u.val < 142 then (⟨143, by decide⟩, ⟨146, by decide⟩, ⟨296, by decide⟩) else (⟨133, by decide⟩, ⟨143, by decide⟩, ⟨144, by decide⟩)
            else
              if u.val < 146 then
                if u.val < 144 then
                  (⟨141, by decide⟩, ⟨142, by decide⟩, ⟨144, by decide⟩)
                else
                  if u.val < 145 then (⟨142, by decide⟩, ⟨143, by decide⟩, ⟨147, by decide⟩) else (⟨138, by decide⟩, ⟨146, by decide⟩, ⟨147, by decide⟩)
              else
                if u.val < 147 then
                  (⟨141, by decide⟩, ⟨145, by decide⟩, ⟨147, by decide⟩)
                else
                  if u.val < 148 then (⟨144, by decide⟩, ⟨145, by decide⟩, ⟨146, by decide⟩) else (⟨150, by decide⟩, ⟨157, by decide⟩, ⟨363, by decide⟩)
          else
            if u.val < 155 then
              if u.val < 152 then
                if u.val < 150 then
                  (⟨133, by decide⟩, ⟨151, by decide⟩, ⟨154, by decide⟩)
                else
                  if u.val < 151 then (⟨148, by decide⟩, ⟨151, by decide⟩, ⟨152, by decide⟩) else (⟨149, by decide⟩, ⟨150, by decide⟩, ⟨152, by decide⟩)
              else
                if u.val < 153 then
                  (⟨150, by decide⟩, ⟨151, by decide⟩, ⟨155, by decide⟩)
                else
                  if u.val < 154 then (⟨154, by decide⟩, ⟨155, by decide⟩, ⟨160, by decide⟩) else (⟨149, by decide⟩, ⟨153, by decide⟩, ⟨155, by decide⟩)
            else
              if u.val < 158 then
                if u.val < 156 then
                  (⟨152, by decide⟩, ⟨153, by decide⟩, ⟨154, by decide⟩)
                else
                  if u.val < 157 then (⟨158, by decide⟩, ⟨161, by decide⟩, ⟨164, by decide⟩) else (⟨148, by decide⟩, ⟨158, by decide⟩, ⟨159, by decide⟩)
              else
                if u.val < 159 then
                  (⟨156, by decide⟩, ⟨157, by decide⟩, ⟨159, by decide⟩)
                else
                  if u.val < 160 then (⟨157, by decide⟩, ⟨158, by decide⟩, ⟨162, by decide⟩) else (⟨153, by decide⟩, ⟨161, by decide⟩, ⟨162, by decide⟩)
        else
          if u.val < 173 then
            if u.val < 167 then
              if u.val < 164 then
                if u.val < 162 then
                  (⟨156, by decide⟩, ⟨160, by decide⟩, ⟨162, by decide⟩)
                else
                  if u.val < 163 then (⟨159, by decide⟩, ⟨160, by decide⟩, ⟨161, by decide⟩) else (⟨165, by decide⟩, ⟨168, by decide⟩, ⟨171, by decide⟩)
              else
                if u.val < 165 then
                  (⟨156, by decide⟩, ⟨165, by decide⟩, ⟨166, by decide⟩)
                else
                  if u.val < 166 then (⟨163, by decide⟩, ⟨164, by decide⟩, ⟨166, by decide⟩) else (⟨164, by decide⟩, ⟨165, by decide⟩, ⟨169, by decide⟩)
            else
              if u.val < 170 then
                if u.val < 168 then
                  (⟨56, by decide⟩, ⟨168, by decide⟩, ⟨169, by decide⟩)
                else
                  if u.val < 169 then (⟨163, by decide⟩, ⟨167, by decide⟩, ⟨169, by decide⟩) else (⟨166, by decide⟩, ⟨167, by decide⟩, ⟨168, by decide⟩)
              else
                if u.val < 171 then
                  (⟨172, by decide⟩, ⟨179, by decide⟩, ⟨186, by decide⟩)
                else
                  if u.val < 172 then (⟨163, by decide⟩, ⟨173, by decide⟩, ⟨176, by decide⟩) else (⟨170, by decide⟩, ⟨173, by decide⟩, ⟨174, by decide⟩)
          else
            if u.val < 179 then
              if u.val < 176 then
                if u.val < 174 then
                  (⟨171, by decide⟩, ⟨172, by decide⟩, ⟨174, by decide⟩)
                else
                  if u.val < 175 then (⟨172, by decide⟩, ⟨173, by decide⟩, ⟨177, by decide⟩) else (⟨176, by decide⟩, ⟨177, by decide⟩, ⟨182, by decide⟩)
              else
                if u.val < 177 then
                  (⟨171, by decide⟩, ⟨175, by decide⟩, ⟨177, by decide⟩)
                else
                  if u.val < 178 then (⟨174, by decide⟩, ⟨175, by decide⟩, ⟨176, by decide⟩) else (⟨180, by decide⟩, ⟨183, by decide⟩, ⟨259, by decide⟩)
            else
              if u.val < 182 then
                if u.val < 180 then
                  (⟨170, by decide⟩, ⟨180, by decide⟩, ⟨181, by decide⟩)
                else
                  if u.val < 181 then (⟨178, by decide⟩, ⟨179, by decide⟩, ⟨181, by decide⟩) else (⟨179, by decide⟩, ⟨180, by decide⟩, ⟨184, by decide⟩)
              else
                if u.val < 183 then
                  (⟨175, by decide⟩, ⟨183, by decide⟩, ⟨184, by decide⟩)
                else
                  if u.val < 184 then (⟨178, by decide⟩, ⟨182, by decide⟩, ⟨184, by decide⟩) else (⟨181, by decide⟩, ⟨182, by decide⟩, ⟨183, by decide⟩)
  else
    if u.val < 277 then
      if u.val < 231 then
        if u.val < 208 then
          if u.val < 196 then
            if u.val < 190 then
              if u.val < 187 then
                if u.val < 186 then (⟨104, by decide⟩, ⟨187, by decide⟩, ⟨194, by decide⟩) else (⟨170, by decide⟩, ⟨188, by decide⟩, ⟨191, by decide⟩)
              else
                if u.val < 188 then
                  (⟨185, by decide⟩, ⟨188, by decide⟩, ⟨189, by decide⟩)
                else
                  if u.val < 189 then (⟨186, by decide⟩, ⟨187, by decide⟩, ⟨189, by decide⟩) else (⟨187, by decide⟩, ⟨188, by decide⟩, ⟨192, by decide⟩)
            else
              if u.val < 193 then
                if u.val < 191 then
                  (⟨191, by decide⟩, ⟨192, by decide⟩, ⟨197, by decide⟩)
                else
                  if u.val < 192 then (⟨186, by decide⟩, ⟨190, by decide⟩, ⟨192, by decide⟩) else (⟨189, by decide⟩, ⟨190, by decide⟩, ⟨191, by decide⟩)
              else
                if u.val < 194 then
                  (⟨195, by decide⟩, ⟨198, by decide⟩, ⟨201, by decide⟩)
                else
                  if u.val < 195 then (⟨185, by decide⟩, ⟨195, by decide⟩, ⟨196, by decide⟩) else (⟨193, by decide⟩, ⟨194, by decide⟩, ⟨196, by decide⟩)
          else
            if u.val < 202 then
              if u.val < 199 then
                if u.val < 197 then
                  (⟨194, by decide⟩, ⟨195, by decide⟩, ⟨199, by decide⟩)
                else
                  if u.val < 198 then (⟨190, by decide⟩, ⟨198, by decide⟩, ⟨199, by decide⟩) else (⟨193, by decide⟩, ⟨197, by decide⟩, ⟨199, by decide⟩)
              else
                if u.val < 200 then
                  (⟨196, by decide⟩, ⟨197, by decide⟩, ⟨198, by decide⟩)
                else
                  if u.val < 201 then (⟨202, by decide⟩, ⟨205, by decide⟩, ⟨208, by decide⟩) else (⟨193, by decide⟩, ⟨202, by decide⟩, ⟨203, by decide⟩)
            else
              if u.val < 205 then
                if u.val < 203 then
                  (⟨200, by decide⟩, ⟨201, by decide⟩, ⟨203, by decide⟩)
                else
                  if u.val < 204 then (⟨201, by decide⟩, ⟨202, by decide⟩, ⟨206, by decide⟩) else (⟨205, by decide⟩, ⟨206, by decide⟩, ⟨315, by decide⟩)
              else
                if u.val < 206 then
                  (⟨200, by decide⟩, ⟨204, by decide⟩, ⟨206, by decide⟩)
                else
                  if u.val < 207 then (⟨203, by decide⟩, ⟨204, by decide⟩, ⟨205, by decide⟩) else (⟨209, by decide⟩, ⟨216, by decide⟩, ⟨223, by decide⟩)
        else
          if u.val < 219 then
            if u.val < 213 then
              if u.val < 210 then
                if u.val < 209 then (⟨200, by decide⟩, ⟨210, by decide⟩, ⟨213, by decide⟩) else (⟨207, by decide⟩, ⟨210, by decide⟩, ⟨211, by decide⟩)
              else
                if u.val < 211 then
                  (⟨208, by decide⟩, ⟨209, by decide⟩, ⟨211, by decide⟩)
                else
                  if u.val < 212 then (⟨209, by decide⟩, ⟨210, by decide⟩, ⟨214, by decide⟩) else (⟨213, by decide⟩, ⟨214, by decide⟩, ⟨219, by decide⟩)
            else
              if u.val < 216 then
                if u.val < 214 then
                  (⟨208, by decide⟩, ⟨212, by decide⟩, ⟨214, by decide⟩)
                else
                  if u.val < 215 then (⟨211, by decide⟩, ⟨212, by decide⟩, ⟨213, by decide⟩) else (⟨0, by decide⟩, ⟨217, by decide⟩, ⟨220, by decide⟩)
              else
                if u.val < 217 then
                  (⟨207, by decide⟩, ⟨217, by decide⟩, ⟨218, by decide⟩)
                else
                  if u.val < 218 then (⟨215, by decide⟩, ⟨216, by decide⟩, ⟨218, by decide⟩) else (⟨216, by decide⟩, ⟨217, by decide⟩, ⟨221, by decide⟩)
          else
            if u.val < 225 then
              if u.val < 222 then
                if u.val < 220 then
                  (⟨212, by decide⟩, ⟨220, by decide⟩, ⟨221, by decide⟩)
                else
                  if u.val < 221 then (⟨215, by decide⟩, ⟨219, by decide⟩, ⟨221, by decide⟩) else (⟨218, by decide⟩, ⟨219, by decide⟩, ⟨220, by decide⟩)
              else
                if u.val < 223 then
                  (⟨67, by decide⟩, ⟨224, by decide⟩, ⟨231, by decide⟩)
                else
                  if u.val < 224 then (⟨207, by decide⟩, ⟨225, by decide⟩, ⟨228, by decide⟩) else (⟨222, by decide⟩, ⟨225, by decide⟩, ⟨226, by decide⟩)
            else
              if u.val < 228 then
                if u.val < 226 then
                  (⟨223, by decide⟩, ⟨224, by decide⟩, ⟨226, by decide⟩)
                else
                  if u.val < 227 then (⟨224, by decide⟩, ⟨225, by decide⟩, ⟨229, by decide⟩) else (⟨228, by decide⟩, ⟨229, by decide⟩, ⟨234, by decide⟩)
              else
                if u.val < 229 then
                  (⟨223, by decide⟩, ⟨227, by decide⟩, ⟨229, by decide⟩)
                else
                  if u.val < 230 then (⟨226, by decide⟩, ⟨227, by decide⟩, ⟨228, by decide⟩) else (⟨232, by decide⟩, ⟨235, by decide⟩, ⟨238, by decide⟩)
      else
        if u.val < 254 then
          if u.val < 242 then
            if u.val < 236 then
              if u.val < 233 then
                if u.val < 232 then (⟨222, by decide⟩, ⟨232, by decide⟩, ⟨233, by decide⟩) else (⟨230, by decide⟩, ⟨231, by decide⟩, ⟨233, by decide⟩)
              else
                if u.val < 234 then
                  (⟨231, by decide⟩, ⟨232, by decide⟩, ⟨236, by decide⟩)
                else
                  if u.val < 235 then (⟨227, by decide⟩, ⟨235, by decide⟩, ⟨236, by decide⟩) else (⟨230, by decide⟩, ⟨234, by decide⟩, ⟨236, by decide⟩)
            else
              if u.val < 239 then
                if u.val < 237 then
                  (⟨233, by decide⟩, ⟨234, by decide⟩, ⟨235, by decide⟩)
                else
                  if u.val < 238 then (⟨239, by decide⟩, ⟨242, by decide⟩, ⟨245, by decide⟩) else (⟨230, by decide⟩, ⟨239, by decide⟩, ⟨240, by decide⟩)
              else
                if u.val < 240 then
                  (⟨237, by decide⟩, ⟨238, by decide⟩, ⟨240, by decide⟩)
                else
                  if u.val < 241 then (⟨238, by decide⟩, ⟨239, by decide⟩, ⟨243, by decide⟩) else (⟨130, by decide⟩, ⟨242, by decide⟩, ⟨243, by decide⟩)
          else
            if u.val < 248 then
              if u.val < 245 then
                if u.val < 243 then
                  (⟨237, by decide⟩, ⟨241, by decide⟩, ⟨243, by decide⟩)
                else
                  if u.val < 244 then (⟨240, by decide⟩, ⟨241, by decide⟩, ⟨242, by decide⟩) else (⟨246, by decide⟩, ⟨253, by decide⟩, ⟨260, by decide⟩)
              else
                if u.val < 246 then
                  (⟨237, by decide⟩, ⟨247, by decide⟩, ⟨250, by decide⟩)
                else
                  if u.val < 247 then (⟨244, by decide⟩, ⟨247, by decide⟩, ⟨248, by decide⟩) else (⟨245, by decide⟩, ⟨246, by decide⟩, ⟨248, by decide⟩)
            else
              if u.val < 251 then
                if u.val < 249 then
                  (⟨246, by decide⟩, ⟨247, by decide⟩, ⟨251, by decide⟩)
                else
                  if u.val < 250 then (⟨250, by decide⟩, ⟨251, by decide⟩, ⟨256, by decide⟩) else (⟨245, by decide⟩, ⟨249, by decide⟩, ⟨251, by decide⟩)
              else
                if u.val < 252 then
                  (⟨248, by decide⟩, ⟨249, by decide⟩, ⟨250, by decide⟩)
                else
                  if u.val < 253 then (⟨254, by decide⟩, ⟨257, by decide⟩, ⟨333, by decide⟩) else (⟨244, by decide⟩, ⟨254, by decide⟩, ⟨255, by decide⟩)
        else
          if u.val < 265 then
            if u.val < 259 then
              if u.val < 256 then
                if u.val < 255 then (⟨252, by decide⟩, ⟨253, by decide⟩, ⟨255, by decide⟩) else (⟨253, by decide⟩, ⟨254, by decide⟩, ⟨258, by decide⟩)
              else
                if u.val < 257 then
                  (⟨249, by decide⟩, ⟨257, by decide⟩, ⟨258, by decide⟩)
                else
                  if u.val < 258 then (⟨252, by decide⟩, ⟨256, by decide⟩, ⟨258, by decide⟩) else (⟨255, by decide⟩, ⟨256, by decide⟩, ⟨257, by decide⟩)
            else
              if u.val < 262 then
                if u.val < 260 then
                  (⟨178, by decide⟩, ⟨261, by decide⟩, ⟨268, by decide⟩)
                else
                  if u.val < 261 then (⟨244, by decide⟩, ⟨262, by decide⟩, ⟨265, by decide⟩) else (⟨259, by decide⟩, ⟨262, by decide⟩, ⟨263, by decide⟩)
              else
                if u.val < 263 then
                  (⟨260, by decide⟩, ⟨261, by decide⟩, ⟨263, by decide⟩)
                else
                  if u.val < 264 then (⟨261, by decide⟩, ⟨262, by decide⟩, ⟨266, by decide⟩) else (⟨265, by decide⟩, ⟨266, by decide⟩, ⟨271, by decide⟩)
          else
            if u.val < 271 then
              if u.val < 268 then
                if u.val < 266 then
                  (⟨260, by decide⟩, ⟨264, by decide⟩, ⟨266, by decide⟩)
                else
                  if u.val < 267 then (⟨263, by decide⟩, ⟨264, by decide⟩, ⟨265, by decide⟩) else (⟨269, by decide⟩, ⟨272, by decide⟩, ⟨275, by decide⟩)
              else
                if u.val < 269 then
                  (⟨259, by decide⟩, ⟨269, by decide⟩, ⟨270, by decide⟩)
                else
                  if u.val < 270 then (⟨267, by decide⟩, ⟨268, by decide⟩, ⟨270, by decide⟩) else (⟨268, by decide⟩, ⟨269, by decide⟩, ⟨273, by decide⟩)
            else
              if u.val < 274 then
                if u.val < 272 then
                  (⟨264, by decide⟩, ⟨272, by decide⟩, ⟨273, by decide⟩)
                else
                  if u.val < 273 then (⟨267, by decide⟩, ⟨271, by decide⟩, ⟨273, by decide⟩) else (⟨270, by decide⟩, ⟨271, by decide⟩, ⟨272, by decide⟩)
              else
                if u.val < 275 then
                  (⟨276, by decide⟩, ⟨279, by decide⟩, ⟨282, by decide⟩)
                else
                  if u.val < 276 then (⟨267, by decide⟩, ⟨276, by decide⟩, ⟨277, by decide⟩) else (⟨274, by decide⟩, ⟨275, by decide⟩, ⟨277, by decide⟩)
    else
      if u.val < 323 then
        if u.val < 300 then
          if u.val < 288 then
            if u.val < 282 then
              if u.val < 279 then
                if u.val < 278 then (⟨275, by decide⟩, ⟨276, by decide⟩, ⟨280, by decide⟩) else (⟨19, by decide⟩, ⟨279, by decide⟩, ⟨280, by decide⟩)
              else
                if u.val < 280 then
                  (⟨274, by decide⟩, ⟨278, by decide⟩, ⟨280, by decide⟩)
                else
                  if u.val < 281 then (⟨277, by decide⟩, ⟨278, by decide⟩, ⟨279, by decide⟩) else (⟨283, by decide⟩, ⟨290, by decide⟩, ⟨297, by decide⟩)
            else
              if u.val < 285 then
                if u.val < 283 then
                  (⟨274, by decide⟩, ⟨284, by decide⟩, ⟨287, by decide⟩)
                else
                  if u.val < 284 then (⟨281, by decide⟩, ⟨284, by decide⟩, ⟨285, by decide⟩) else (⟨282, by decide⟩, ⟨283, by decide⟩, ⟨285, by decide⟩)
              else
                if u.val < 286 then
                  (⟨283, by decide⟩, ⟨284, by decide⟩, ⟨288, by decide⟩)
                else
                  if u.val < 287 then (⟨287, by decide⟩, ⟨288, by decide⟩, ⟨293, by decide⟩) else (⟨282, by decide⟩, ⟨286, by decide⟩, ⟨288, by decide⟩)
          else
            if u.val < 294 then
              if u.val < 291 then
                if u.val < 289 then
                  (⟨285, by decide⟩, ⟨286, by decide⟩, ⟨287, by decide⟩)
                else
                  if u.val < 290 then (⟨74, by decide⟩, ⟨291, by decide⟩, ⟨294, by decide⟩) else (⟨281, by decide⟩, ⟨291, by decide⟩, ⟨292, by decide⟩)
              else
                if u.val < 292 then
                  (⟨289, by decide⟩, ⟨290, by decide⟩, ⟨292, by decide⟩)
                else
                  if u.val < 293 then (⟨290, by decide⟩, ⟨291, by decide⟩, ⟨295, by decide⟩) else (⟨286, by decide⟩, ⟨294, by decide⟩, ⟨295, by decide⟩)
            else
              if u.val < 297 then
                if u.val < 295 then
                  (⟨289, by decide⟩, ⟨293, by decide⟩, ⟨295, by decide⟩)
                else
                  if u.val < 296 then (⟨292, by decide⟩, ⟨293, by decide⟩, ⟨294, by decide⟩) else (⟨141, by decide⟩, ⟨298, by decide⟩, ⟨305, by decide⟩)
              else
                if u.val < 298 then
                  (⟨281, by decide⟩, ⟨299, by decide⟩, ⟨302, by decide⟩)
                else
                  if u.val < 299 then (⟨296, by decide⟩, ⟨299, by decide⟩, ⟨300, by decide⟩) else (⟨297, by decide⟩, ⟨298, by decide⟩, ⟨300, by decide⟩)
        else
          if u.val < 311 then
            if u.val < 305 then
              if u.val < 302 then
                if u.val < 301 then (⟨298, by decide⟩, ⟨299, by decide⟩, ⟨303, by decide⟩) else (⟨302, by decide⟩, ⟨303, by decide⟩, ⟨308, by decide⟩)
              else
                if u.val < 303 then
                  (⟨297, by decide⟩, ⟨301, by decide⟩, ⟨303, by decide⟩)
                else
                  if u.val < 304 then (⟨300, by decide⟩, ⟨301, by decide⟩, ⟨302, by decide⟩) else (⟨306, by decide⟩, ⟨309, by decide⟩, ⟨312, by decide⟩)
            else
              if u.val < 308 then
                if u.val < 306 then
                  (⟨296, by decide⟩, ⟨306, by decide⟩, ⟨307, by decide⟩)
                else
                  if u.val < 307 then (⟨304, by decide⟩, ⟨305, by decide⟩, ⟨307, by decide⟩) else (⟨305, by decide⟩, ⟨306, by decide⟩, ⟨310, by decide⟩)
              else
                if u.val < 309 then
                  (⟨301, by decide⟩, ⟨309, by decide⟩, ⟨310, by decide⟩)
                else
                  if u.val < 310 then (⟨304, by decide⟩, ⟨308, by decide⟩, ⟨310, by decide⟩) else (⟨307, by decide⟩, ⟨308, by decide⟩, ⟨309, by decide⟩)
          else
            if u.val < 317 then
              if u.val < 314 then
                if u.val < 312 then
                  (⟨313, by decide⟩, ⟨316, by decide⟩, ⟨319, by decide⟩)
                else
                  if u.val < 313 then (⟨304, by decide⟩, ⟨313, by decide⟩, ⟨314, by decide⟩) else (⟨311, by decide⟩, ⟨312, by decide⟩, ⟨314, by decide⟩)
              else
                if u.val < 315 then
                  (⟨312, by decide⟩, ⟨313, by decide⟩, ⟨317, by decide⟩)
                else
                  if u.val < 316 then (⟨204, by decide⟩, ⟨316, by decide⟩, ⟨317, by decide⟩) else (⟨311, by decide⟩, ⟨315, by decide⟩, ⟨317, by decide⟩)
            else
              if u.val < 320 then
                if u.val < 318 then
                  (⟨314, by decide⟩, ⟨315, by decide⟩, ⟨316, by decide⟩)
                else
                  if u.val < 319 then (⟨320, by decide⟩, ⟨327, by decide⟩, ⟨334, by decide⟩) else (⟨311, by decide⟩, ⟨321, by decide⟩, ⟨324, by decide⟩)
              else
                if u.val < 321 then
                  (⟨318, by decide⟩, ⟨321, by decide⟩, ⟨322, by decide⟩)
                else
                  if u.val < 322 then (⟨319, by decide⟩, ⟨320, by decide⟩, ⟨322, by decide⟩) else (⟨320, by decide⟩, ⟨321, by decide⟩, ⟨325, by decide⟩)
      else
        if u.val < 346 then
          if u.val < 334 then
            if u.val < 328 then
              if u.val < 325 then
                if u.val < 324 then (⟨324, by decide⟩, ⟨325, by decide⟩, ⟨330, by decide⟩) else (⟨319, by decide⟩, ⟨323, by decide⟩, ⟨325, by decide⟩)
              else
                if u.val < 326 then
                  (⟨322, by decide⟩, ⟨323, by decide⟩, ⟨324, by decide⟩)
                else
                  if u.val < 327 then (⟨37, by decide⟩, ⟨328, by decide⟩, ⟨331, by decide⟩) else (⟨318, by decide⟩, ⟨328, by decide⟩, ⟨329, by decide⟩)
            else
              if u.val < 331 then
                if u.val < 329 then
                  (⟨326, by decide⟩, ⟨327, by decide⟩, ⟨329, by decide⟩)
                else
                  if u.val < 330 then (⟨327, by decide⟩, ⟨328, by decide⟩, ⟨332, by decide⟩) else (⟨323, by decide⟩, ⟨331, by decide⟩, ⟨332, by decide⟩)
              else
                if u.val < 332 then
                  (⟨326, by decide⟩, ⟨330, by decide⟩, ⟨332, by decide⟩)
                else
                  if u.val < 333 then (⟨329, by decide⟩, ⟨330, by decide⟩, ⟨331, by decide⟩) else (⟨252, by decide⟩, ⟨335, by decide⟩, ⟨342, by decide⟩)
          else
            if u.val < 340 then
              if u.val < 337 then
                if u.val < 335 then
                  (⟨318, by decide⟩, ⟨336, by decide⟩, ⟨339, by decide⟩)
                else
                  if u.val < 336 then (⟨333, by decide⟩, ⟨336, by decide⟩, ⟨337, by decide⟩) else (⟨334, by decide⟩, ⟨335, by decide⟩, ⟨337, by decide⟩)
              else
                if u.val < 338 then
                  (⟨335, by decide⟩, ⟨336, by decide⟩, ⟨340, by decide⟩)
                else
                  if u.val < 339 then (⟨339, by decide⟩, ⟨340, by decide⟩, ⟨345, by decide⟩) else (⟨334, by decide⟩, ⟨338, by decide⟩, ⟨340, by decide⟩)
            else
              if u.val < 343 then
                if u.val < 341 then
                  (⟨337, by decide⟩, ⟨338, by decide⟩, ⟨339, by decide⟩)
                else
                  if u.val < 342 then (⟨343, by decide⟩, ⟨346, by decide⟩, ⟨349, by decide⟩) else (⟨333, by decide⟩, ⟨343, by decide⟩, ⟨344, by decide⟩)
              else
                if u.val < 344 then
                  (⟨341, by decide⟩, ⟨342, by decide⟩, ⟨344, by decide⟩)
                else
                  if u.val < 345 then (⟨342, by decide⟩, ⟨343, by decide⟩, ⟨347, by decide⟩) else (⟨338, by decide⟩, ⟨346, by decide⟩, ⟨347, by decide⟩)
        else
          if u.val < 358 then
            if u.val < 352 then
              if u.val < 349 then
                if u.val < 347 then
                  (⟨341, by decide⟩, ⟨345, by decide⟩, ⟨347, by decide⟩)
                else
                  if u.val < 348 then (⟨344, by decide⟩, ⟨345, by decide⟩, ⟨346, by decide⟩) else (⟨350, by decide⟩, ⟨353, by decide⟩, ⟨356, by decide⟩)
              else
                if u.val < 350 then
                  (⟨341, by decide⟩, ⟨350, by decide⟩, ⟨351, by decide⟩)
                else
                  if u.val < 351 then (⟨348, by decide⟩, ⟨349, by decide⟩, ⟨351, by decide⟩) else (⟨349, by decide⟩, ⟨350, by decide⟩, ⟨354, by decide⟩)
            else
              if u.val < 355 then
                if u.val < 353 then
                  (⟨93, by decide⟩, ⟨353, by decide⟩, ⟨354, by decide⟩)
                else
                  if u.val < 354 then (⟨348, by decide⟩, ⟨352, by decide⟩, ⟨354, by decide⟩) else (⟨351, by decide⟩, ⟨352, by decide⟩, ⟨353, by decide⟩)
              else
                if u.val < 356 then
                  (⟨1, by decide⟩, ⟨357, by decide⟩, ⟨364, by decide⟩)
                else
                  if u.val < 357 then (⟨348, by decide⟩, ⟨358, by decide⟩, ⟨361, by decide⟩) else (⟨355, by decide⟩, ⟨358, by decide⟩, ⟨359, by decide⟩)
          else
            if u.val < 364 then
              if u.val < 361 then
                if u.val < 359 then
                  (⟨356, by decide⟩, ⟨357, by decide⟩, ⟨359, by decide⟩)
                else
                  if u.val < 360 then (⟨357, by decide⟩, ⟨358, by decide⟩, ⟨362, by decide⟩) else (⟨361, by decide⟩, ⟨362, by decide⟩, ⟨367, by decide⟩)
              else
                if u.val < 362 then
                  (⟨356, by decide⟩, ⟨360, by decide⟩, ⟨362, by decide⟩)
                else
                  if u.val < 363 then (⟨359, by decide⟩, ⟨360, by decide⟩, ⟨361, by decide⟩) else (⟨148, by decide⟩, ⟨365, by decide⟩, ⟨368, by decide⟩)
            else
              if u.val < 367 then
                if u.val < 365 then
                  (⟨355, by decide⟩, ⟨365, by decide⟩, ⟨366, by decide⟩)
                else
                  if u.val < 366 then (⟨363, by decide⟩, ⟨364, by decide⟩, ⟨366, by decide⟩) else (⟨364, by decide⟩, ⟨365, by decide⟩, ⟨369, by decide⟩)
              else
                if u.val < 368 then
                  (⟨360, by decide⟩, ⟨368, by decide⟩, ⟨369, by decide⟩)
                else
                  if u.val < 369 then (⟨363, by decide⟩, ⟨367, by decide⟩, ⟨369, by decide⟩) else (⟨366, by decide⟩, ⟨367, by decide⟩, ⟨368, by decide⟩)

def rot (u : Fin 370) (i : Fin 3) : Fin 370 :=
  match i with
  | ⟨0, _⟩ => (rotTriple u).1
  | ⟨1, _⟩ => (rotTriple u).2.1
  | ⟨2, _⟩ => (rotTriple u).2.2

def adjBool (u v : Fin 370) : Bool :=
  let r := rotTriple u
  (r.1 == v) || (r.2.1 == v) || (r.2.2 == v)

private lemma adjBool_eq_true_iff (u v : Fin 370) :
    adjBool u v = true ↔ ∃ i : Fin 3, rot u i = v := by
  constructor
  · intro h
    simp only [adjBool, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (h | h) | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
  · rintro ⟨⟨i, hi⟩, rfl⟩
    match i, hi with
    | 0, _ => simp [adjBool, rot]
    | 1, _ => simp [adjBool, rot]
    | 2, _ => simp [adjBool, rot]

private lemma rot_ne_self : ∀ u : Fin 370, ∀ i : Fin 3, rot u i ≠ u := by decide
private lemma rot_inj : ∀ u : Fin 370, ∀ i j : Fin 3, rot u i = rot u j → i = j := by decide
private lemma rot_symm_exists : ∀ u : Fin 370, ∀ i : Fin 3, ∃ j : Fin 3, rot (rot u i) j = u := by decide

private lemma adjBool_symm : Std.Symm (fun u v => adjBool u v = true) :=
  ⟨fun u v huv => by
    rw [adjBool_eq_true_iff] at huv ⊢
    rcases huv with ⟨i, rfl⟩
    exact rot_symm_exists u i⟩

private lemma adjBool_loopless : Std.Irrefl (fun u v => adjBool u v = true) :=
  ⟨fun u hu => by
    rw [adjBool_eq_true_iff] at hu
    rcases hu with ⟨i, hi⟩
    exact rot_ne_self u i hi⟩

def deVallibusF5_370 : SimpleGraph (Fin 370) where
  Adj u v := adjBool u v = true
  symm := adjBool_symm
  loopless := adjBool_loopless

instance : DecidableRel deVallibusF5_370.Adj :=
  fun u v => inferInstanceAs (Decidable (adjBool u v = true))

private lemma adj_iff_exists_rot (u v : Fin 370) :
    deVallibusF5_370.Adj u v ↔ ∃ i : Fin 3, rot u i = v :=
  adjBool_eq_true_iff u v

/-! ## Section 2. 3-Regularity, Edge Count, and Connectedness -/

lemma neighborFinset_eq_rot (u : Fin 370) :
    deVallibusF5_370.neighborFinset u = {rot u 0, rot u 1, rot u 2} := by
  ext v
  simp only [SimpleGraph.mem_neighborFinset, adj_iff_exists_rot, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨i, hi⟩, rfl⟩
    match i, hi with
    | 0, _ => left; rfl
    | 1, _ => right; left; rfl
    | 2, _ => right; right; rfl
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

theorem deVallibusF5_370_cubic : ∀ v : Fin 370, deVallibusF5_370.degree v = 3 := by
  intro v
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_eq_rot]
  have h01 : rot v 0 ≠ rot v 1 := fun h => absurd (rot_inj v 0 1 h) (by decide)
  have h02 : rot v 0 ≠ rot v 2 := fun h => absurd (rot_inj v 0 2 h) (by decide)
  have h12 : rot v 1 ≠ rot v 2 := fun h => absurd (rot_inj v 1 2 h) (by decide)
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [h12]
  · simp [h01, h02]

theorem deVallibusF5_370_card_edges : deVallibusF5_370.edgeFinset.card = 555 := by
  have hsum := deVallibusF5_370.sum_degrees_eq_twice_card_edges
  have hdeg : ∑ v : Fin 370, deVallibusF5_370.degree v = 1110 := by simp [deVallibusF5_370_cubic]
  omega

def bfsParent (u : Fin 370) : Fin 370 :=
  if u.val < 185 then
    if u.val < 92 then
      if u.val < 46 then
        if u.val < 23 then
          if u.val < 11 then
            if u.val < 5 then
              if u.val < 2 then
                if u.val < 1 then ⟨0, by decide⟩ else ⟨3, by decide⟩
              else
                if u.val < 3 then
                  ⟨0, by decide⟩
                else
                  if u.val < 4 then ⟨2, by decide⟩ else ⟨2, by decide⟩
            else
              if u.val < 8 then
                if u.val < 6 then
                  ⟨7, by decide⟩
                else
                  if u.val < 7 then ⟨1, by decide⟩ else ⟨4, by decide⟩
              else
                if u.val < 9 then
                  ⟨10, by decide⟩
                else
                  if u.val < 10 then ⟨0, by decide⟩ else ⟨9, by decide⟩
          else
            if u.val < 17 then
              if u.val < 14 then
                if u.val < 12 then
                  ⟨9, by decide⟩
                else
                  if u.val < 13 then ⟨14, by decide⟩ else ⟨8, by decide⟩
              else
                if u.val < 15 then
                  ⟨11, by decide⟩
                else
                  if u.val < 16 then ⟨17, by decide⟩ else ⟨8, by decide⟩
            else
              if u.val < 20 then
                if u.val < 18 then
                  ⟨16, by decide⟩
                else
                  if u.val < 19 then ⟨16, by decide⟩ else ⟨21, by decide⟩
              else
                if u.val < 21 then
                  ⟨15, by decide⟩
                else
                  if u.val < 22 then ⟨18, by decide⟩ else ⟨24, by decide⟩
        else
          if u.val < 34 then
            if u.val < 28 then
              if u.val < 25 then
                if u.val < 24 then ⟨15, by decide⟩ else ⟨25, by decide⟩
              else
                if u.val < 26 then
                  ⟨23, by decide⟩
                else
                  if u.val < 27 then ⟨25, by decide⟩ else ⟨28, by decide⟩
            else
              if u.val < 31 then
                if u.val < 29 then
                  ⟨23, by decide⟩
                else
                  if u.val < 30 then ⟨28, by decide⟩ else ⟨35, by decide⟩
              else
                if u.val < 32 then
                  ⟨22, by decide⟩
                else
                  if u.val < 33 then ⟨31, by decide⟩ else ⟨31, by decide⟩
          else
            if u.val < 40 then
              if u.val < 37 then
                if u.val < 35 then
                  ⟨27, by decide⟩
                else
                  if u.val < 36 then ⟨34, by decide⟩ else ⟨34, by decide⟩
              else
                if u.val < 38 then
                  ⟨39, by decide⟩
                else
                  if u.val < 39 then ⟨22, by decide⟩ else ⟨40, by decide⟩
            else
              if u.val < 43 then
                if u.val < 41 then
                  ⟨38, by decide⟩
                else
                  if u.val < 42 then ⟨40, by decide⟩ else ⟨43, by decide⟩
              else
                if u.val < 44 then
                  ⟨38, by decide⟩
                else
                  if u.val < 45 then ⟨43, by decide⟩ else ⟨50, by decide⟩
      else
        if u.val < 69 then
          if u.val < 57 then
            if u.val < 51 then
              if u.val < 48 then
                if u.val < 47 then ⟨37, by decide⟩ else ⟨46, by decide⟩
              else
                if u.val < 49 then
                  ⟨46, by decide⟩
                else
                  if u.val < 50 then ⟨42, by decide⟩ else ⟨49, by decide⟩
            else
              if u.val < 54 then
                if u.val < 52 then
                  ⟨49, by decide⟩
                else
                  if u.val < 53 then ⟨60, by decide⟩ else ⟨45, by decide⟩
              else
                if u.val < 55 then
                  ⟨52, by decide⟩
                else
                  if u.val < 56 then ⟨54, by decide⟩ else ⟨167, by decide⟩
          else
            if u.val < 63 then
              if u.val < 60 then
                if u.val < 58 then
                  ⟨52, by decide⟩
                else
                  if u.val < 59 then ⟨56, by decide⟩ else ⟨68, by decide⟩
              else
                if u.val < 61 then
                  ⟨65, by decide⟩
                else
                  if u.val < 62 then ⟨59, by decide⟩ else ⟨61, by decide⟩
            else
              if u.val < 66 then
                if u.val < 64 then
                  ⟨61, by decide⟩
                else
                  if u.val < 65 then ⟨71, by decide⟩ else ⟨64, by decide⟩
              else
                if u.val < 67 then
                  ⟨64, by decide⟩
                else
                  if u.val < 68 then ⟨222, by decide⟩ else ⟨69, by decide⟩
        else
          if u.val < 80 then
            if u.val < 74 then
              if u.val < 71 then
                if u.val < 70 then ⟨67, by decide⟩ else ⟨69, by decide⟩
              else
                if u.val < 72 then
                  ⟨72, by decide⟩
                else
                  if u.val < 73 then ⟨67, by decide⟩ else ⟨72, by decide⟩
            else
              if u.val < 77 then
                if u.val < 75 then
                  ⟨76, by decide⟩
                else
                  if u.val < 76 then ⟨59, by decide⟩ else ⟨77, by decide⟩
              else
                if u.val < 78 then
                  ⟨75, by decide⟩
                else
                  if u.val < 79 then ⟨77, by decide⟩ else ⟨80, by decide⟩
          else
            if u.val < 86 then
              if u.val < 83 then
                if u.val < 81 then
                  ⟨75, by decide⟩
                else
                  if u.val < 82 then ⟨80, by decide⟩ else ⟨90, by decide⟩
              else
                if u.val < 84 then
                  ⟨84, by decide⟩
                else
                  if u.val < 85 then ⟨82, by decide⟩ else ⟨84, by decide⟩
            else
              if u.val < 89 then
                if u.val < 87 then
                  ⟨79, by decide⟩
                else
                  if u.val < 88 then ⟨82, by decide⟩ else ⟨87, by decide⟩
              else
                if u.val < 90 then
                  ⟨94, by decide⟩
                else
                  if u.val < 91 then ⟨92, by decide⟩ else ⟨89, by decide⟩
    else
      if u.val < 138 then
        if u.val < 115 then
          if u.val < 103 then
            if u.val < 97 then
              if u.val < 94 then
                if u.val < 93 then ⟨95, by decide⟩ else ⟨352, by decide⟩
              else
                if u.val < 95 then
                  ⟨93, by decide⟩
                else
                  if u.val < 96 then ⟨93, by decide⟩ else ⟨98, by decide⟩
            else
              if u.val < 100 then
                if u.val < 98 then
                  ⟨89, by decide⟩
                else
                  if u.val < 99 then ⟨99, by decide⟩ else ⟨97, by decide⟩
              else
                if u.val < 101 then
                  ⟨99, by decide⟩
                else
                  if u.val < 102 then ⟨102, by decide⟩ else ⟨97, by decide⟩
          else
            if u.val < 109 then
              if u.val < 106 then
                if u.val < 104 then
                  ⟨102, by decide⟩
                else
                  if u.val < 105 then ⟨185, by decide⟩ else ⟨106, by decide⟩
              else
                if u.val < 107 then
                  ⟨104, by decide⟩
                else
                  if u.val < 108 then ⟨106, by decide⟩ else ⟨109, by decide⟩
            else
              if u.val < 112 then
                if u.val < 110 then
                  ⟨104, by decide⟩
                else
                  if u.val < 111 then ⟨109, by decide⟩ else ⟨30, by decide⟩
              else
                if u.val < 113 then
                  ⟨114, by decide⟩
                else
                  if u.val < 114 then ⟨111, by decide⟩ else ⟨113, by decide⟩
        else
          if u.val < 126 then
            if u.val < 120 then
              if u.val < 117 then
                if u.val < 116 then ⟨113, by decide⟩ else ⟨118, by decide⟩
              else
                if u.val < 118 then
                  ⟨112, by decide⟩
                else
                  if u.val < 119 then ⟨115, by decide⟩ else ⟨121, by decide⟩
            else
              if u.val < 123 then
                if u.val < 121 then
                  ⟨111, by decide⟩
                else
                  if u.val < 122 then ⟨120, by decide⟩ else ⟨120, by decide⟩
              else
                if u.val < 124 then
                  ⟨125, by decide⟩
                else
                  if u.val < 125 then ⟨119, by decide⟩ else ⟨122, by decide⟩
          else
            if u.val < 132 then
              if u.val < 129 then
                if u.val < 127 then
                  ⟨134, by decide⟩
                else
                  if u.val < 128 then ⟨119, by decide⟩ else ⟨126, by decide⟩
              else
                if u.val < 130 then
                  ⟨132, by decide⟩
                else
                  if u.val < 131 then ⟨241, by decide⟩ else ⟨130, by decide⟩
            else
              if u.val < 135 then
                if u.val < 133 then
                  ⟨130, by decide⟩
                else
                  if u.val < 134 then ⟨149, by decide⟩ else ⟨136, by decide⟩
              else
                if u.val < 136 then
                  ⟨133, by decide⟩
                else
                  if u.val < 137 then ⟨135, by decide⟩ else ⟨135, by decide⟩
      else
        if u.val < 161 then
          if u.val < 149 then
            if u.val < 143 then
              if u.val < 140 then
                if u.val < 139 then ⟨140, by decide⟩ else ⟨134, by decide⟩
              else
                if u.val < 141 then
                  ⟨137, by decide⟩
                else
                  if u.val < 142 then ⟨143, by decide⟩ else ⟨133, by decide⟩
            else
              if u.val < 146 then
                if u.val < 144 then
                  ⟨142, by decide⟩
                else
                  if u.val < 145 then ⟨142, by decide⟩ else ⟨147, by decide⟩
              else
                if u.val < 147 then
                  ⟨141, by decide⟩
                else
                  if u.val < 148 then ⟨144, by decide⟩ else ⟨363, by decide⟩
          else
            if u.val < 155 then
              if u.val < 152 then
                if u.val < 150 then
                  ⟨151, by decide⟩
                else
                  if u.val < 151 then ⟨148, by decide⟩ else ⟨150, by decide⟩
              else
                if u.val < 153 then
                  ⟨150, by decide⟩
                else
                  if u.val < 154 then ⟨155, by decide⟩ else ⟨149, by decide⟩
            else
              if u.val < 158 then
                if u.val < 156 then
                  ⟨152, by decide⟩
                else
                  if u.val < 157 then ⟨158, by decide⟩ else ⟨148, by decide⟩
              else
                if u.val < 159 then
                  ⟨157, by decide⟩
                else
                  if u.val < 160 then ⟨157, by decide⟩ else ⟨162, by decide⟩
        else
          if u.val < 173 then
            if u.val < 167 then
              if u.val < 164 then
                if u.val < 162 then
                  ⟨156, by decide⟩
                else
                  if u.val < 163 then ⟨159, by decide⟩ else ⟨165, by decide⟩
              else
                if u.val < 165 then
                  ⟨156, by decide⟩
                else
                  if u.val < 166 then ⟨164, by decide⟩ else ⟨164, by decide⟩
            else
              if u.val < 170 then
                if u.val < 168 then
                  ⟨169, by decide⟩
                else
                  if u.val < 169 then ⟨163, by decide⟩ else ⟨166, by decide⟩
              else
                if u.val < 171 then
                  ⟨186, by decide⟩
                else
                  if u.val < 172 then ⟨163, by decide⟩ else ⟨173, by decide⟩
          else
            if u.val < 179 then
              if u.val < 176 then
                if u.val < 174 then
                  ⟨171, by decide⟩
                else
                  if u.val < 175 then ⟨173, by decide⟩ else ⟨176, by decide⟩
              else
                if u.val < 177 then
                  ⟨171, by decide⟩
                else
                  if u.val < 178 then ⟨176, by decide⟩ else ⟨259, by decide⟩
            else
              if u.val < 182 then
                if u.val < 180 then
                  ⟨170, by decide⟩
                else
                  if u.val < 181 then ⟨178, by decide⟩ else ⟨180, by decide⟩
              else
                if u.val < 183 then
                  ⟨175, by decide⟩
                else
                  if u.val < 184 then ⟨178, by decide⟩ else ⟨183, by decide⟩
  else
    if u.val < 277 then
      if u.val < 231 then
        if u.val < 208 then
          if u.val < 196 then
            if u.val < 190 then
              if u.val < 187 then
                if u.val < 186 then ⟨194, by decide⟩ else ⟨191, by decide⟩
              else
                if u.val < 188 then
                  ⟨185, by decide⟩
                else
                  if u.val < 189 then ⟨187, by decide⟩ else ⟨187, by decide⟩
            else
              if u.val < 193 then
                if u.val < 191 then
                  ⟨197, by decide⟩
                else
                  if u.val < 192 then ⟨190, by decide⟩ else ⟨190, by decide⟩
              else
                if u.val < 194 then
                  ⟨201, by decide⟩
                else
                  if u.val < 195 then ⟨195, by decide⟩ else ⟨193, by decide⟩
          else
            if u.val < 202 then
              if u.val < 199 then
                if u.val < 197 then
                  ⟨195, by decide⟩
                else
                  if u.val < 198 then ⟨198, by decide⟩ else ⟨193, by decide⟩
              else
                if u.val < 200 then
                  ⟨198, by decide⟩
                else
                  if u.val < 201 then ⟨208, by decide⟩ else ⟨202, by decide⟩
            else
              if u.val < 205 then
                if u.val < 203 then
                  ⟨200, by decide⟩
                else
                  if u.val < 204 then ⟨202, by decide⟩ else ⟨205, by decide⟩
              else
                if u.val < 206 then
                  ⟨200, by decide⟩
                else
                  if u.val < 207 then ⟨205, by decide⟩ else ⟨216, by decide⟩
        else
          if u.val < 219 then
            if u.val < 213 then
              if u.val < 210 then
                if u.val < 209 then ⟨213, by decide⟩ else ⟨207, by decide⟩
              else
                if u.val < 211 then
                  ⟨209, by decide⟩
                else
                  if u.val < 212 then ⟨209, by decide⟩ else ⟨219, by decide⟩
            else
              if u.val < 216 then
                if u.val < 214 then
                  ⟨212, by decide⟩
                else
                  if u.val < 215 then ⟨212, by decide⟩ else ⟨0, by decide⟩
              else
                if u.val < 217 then
                  ⟨217, by decide⟩
                else
                  if u.val < 218 then ⟨215, by decide⟩ else ⟨217, by decide⟩
          else
            if u.val < 225 then
              if u.val < 222 then
                if u.val < 220 then
                  ⟨220, by decide⟩
                else
                  if u.val < 221 then ⟨215, by decide⟩ else ⟨220, by decide⟩
              else
                if u.val < 223 then
                  ⟨224, by decide⟩
                else
                  if u.val < 224 then ⟨207, by decide⟩ else ⟨225, by decide⟩
            else
              if u.val < 228 then
                if u.val < 226 then
                  ⟨223, by decide⟩
                else
                  if u.val < 227 then ⟨225, by decide⟩ else ⟨228, by decide⟩
              else
                if u.val < 229 then
                  ⟨223, by decide⟩
                else
                  if u.val < 230 then ⟨228, by decide⟩ else ⟨235, by decide⟩
      else
        if u.val < 254 then
          if u.val < 242 then
            if u.val < 236 then
              if u.val < 233 then
                if u.val < 232 then ⟨222, by decide⟩ else ⟨231, by decide⟩
              else
                if u.val < 234 then
                  ⟨231, by decide⟩
                else
                  if u.val < 235 then ⟨227, by decide⟩ else ⟨234, by decide⟩
            else
              if u.val < 239 then
                if u.val < 237 then
                  ⟨234, by decide⟩
                else
                  if u.val < 238 then ⟨239, by decide⟩ else ⟨230, by decide⟩
              else
                if u.val < 240 then
                  ⟨238, by decide⟩
                else
                  if u.val < 241 then ⟨238, by decide⟩ else ⟨243, by decide⟩
          else
            if u.val < 248 then
              if u.val < 245 then
                if u.val < 243 then
                  ⟨237, by decide⟩
                else
                  if u.val < 244 then ⟨240, by decide⟩ else ⟨246, by decide⟩
              else
                if u.val < 246 then
                  ⟨237, by decide⟩
                else
                  if u.val < 247 then ⟨247, by decide⟩ else ⟨245, by decide⟩
            else
              if u.val < 251 then
                if u.val < 249 then
                  ⟨247, by decide⟩
                else
                  if u.val < 250 then ⟨250, by decide⟩ else ⟨245, by decide⟩
              else
                if u.val < 252 then
                  ⟨250, by decide⟩
                else
                  if u.val < 253 then ⟨333, by decide⟩ else ⟨254, by decide⟩
        else
          if u.val < 265 then
            if u.val < 259 then
              if u.val < 256 then
                if u.val < 255 then ⟨252, by decide⟩ else ⟨254, by decide⟩
              else
                if u.val < 257 then
                  ⟨257, by decide⟩
                else
                  if u.val < 258 then ⟨252, by decide⟩ else ⟨257, by decide⟩
            else
              if u.val < 262 then
                if u.val < 260 then
                  ⟨268, by decide⟩
                else
                  if u.val < 261 then ⟨265, by decide⟩ else ⟨259, by decide⟩
              else
                if u.val < 263 then
                  ⟨261, by decide⟩
                else
                  if u.val < 264 then ⟨261, by decide⟩ else ⟨271, by decide⟩
          else
            if u.val < 271 then
              if u.val < 268 then
                if u.val < 266 then
                  ⟨264, by decide⟩
                else
                  if u.val < 267 then ⟨264, by decide⟩ else ⟨275, by decide⟩
              else
                if u.val < 269 then
                  ⟨269, by decide⟩
                else
                  if u.val < 270 then ⟨267, by decide⟩ else ⟨269, by decide⟩
            else
              if u.val < 274 then
                if u.val < 272 then
                  ⟨272, by decide⟩
                else
                  if u.val < 273 then ⟨267, by decide⟩ else ⟨272, by decide⟩
              else
                if u.val < 275 then
                  ⟨279, by decide⟩
                else
                  if u.val < 276 then ⟨277, by decide⟩ else ⟨274, by decide⟩
    else
      if u.val < 323 then
        if u.val < 300 then
          if u.val < 288 then
            if u.val < 282 then
              if u.val < 279 then
                if u.val < 278 then ⟨280, by decide⟩ else ⟨19, by decide⟩
              else
                if u.val < 280 then
                  ⟨278, by decide⟩
                else
                  if u.val < 281 then ⟨278, by decide⟩ else ⟨283, by decide⟩
            else
              if u.val < 285 then
                if u.val < 283 then
                  ⟨274, by decide⟩
                else
                  if u.val < 284 then ⟨284, by decide⟩ else ⟨282, by decide⟩
              else
                if u.val < 286 then
                  ⟨284, by decide⟩
                else
                  if u.val < 287 then ⟨287, by decide⟩ else ⟨282, by decide⟩
          else
            if u.val < 294 then
              if u.val < 291 then
                if u.val < 289 then
                  ⟨287, by decide⟩
                else
                  if u.val < 290 then ⟨294, by decide⟩ else ⟨281, by decide⟩
              else
                if u.val < 292 then
                  ⟨290, by decide⟩
                else
                  if u.val < 293 then ⟨290, by decide⟩ else ⟨286, by decide⟩
            else
              if u.val < 297 then
                if u.val < 295 then
                  ⟨293, by decide⟩
                else
                  if u.val < 296 then ⟨293, by decide⟩ else ⟨141, by decide⟩
              else
                if u.val < 298 then
                  ⟨281, by decide⟩
                else
                  if u.val < 299 then ⟨296, by decide⟩ else ⟨297, by decide⟩
        else
          if u.val < 311 then
            if u.val < 305 then
              if u.val < 302 then
                if u.val < 301 then ⟨299, by decide⟩ else ⟨302, by decide⟩
              else
                if u.val < 303 then
                  ⟨297, by decide⟩
                else
                  if u.val < 304 then ⟨302, by decide⟩ else ⟨312, by decide⟩
            else
              if u.val < 308 then
                if u.val < 306 then
                  ⟨306, by decide⟩
                else
                  if u.val < 307 then ⟨304, by decide⟩ else ⟨306, by decide⟩
              else
                if u.val < 309 then
                  ⟨309, by decide⟩
                else
                  if u.val < 310 then ⟨304, by decide⟩ else ⟨309, by decide⟩
          else
            if u.val < 317 then
              if u.val < 314 then
                if u.val < 312 then
                  ⟨316, by decide⟩
                else
                  if u.val < 313 then ⟨314, by decide⟩ else ⟨311, by decide⟩
              else
                if u.val < 315 then
                  ⟨317, by decide⟩
                else
                  if u.val < 316 then ⟨204, by decide⟩ else ⟨315, by decide⟩
            else
              if u.val < 320 then
                if u.val < 318 then
                  ⟨315, by decide⟩
                else
                  if u.val < 319 then ⟨320, by decide⟩ else ⟨311, by decide⟩
              else
                if u.val < 321 then
                  ⟨321, by decide⟩
                else
                  if u.val < 322 then ⟨319, by decide⟩ else ⟨321, by decide⟩
      else
        if u.val < 346 then
          if u.val < 334 then
            if u.val < 328 then
              if u.val < 325 then
                if u.val < 324 then ⟨324, by decide⟩ else ⟨319, by decide⟩
              else
                if u.val < 326 then
                  ⟨324, by decide⟩
                else
                  if u.val < 327 then ⟨37, by decide⟩ else ⟨328, by decide⟩
            else
              if u.val < 331 then
                if u.val < 329 then
                  ⟨326, by decide⟩
                else
                  if u.val < 330 then ⟨328, by decide⟩ else ⟨323, by decide⟩
              else
                if u.val < 332 then
                  ⟨326, by decide⟩
                else
                  if u.val < 333 then ⟨331, by decide⟩ else ⟨342, by decide⟩
          else
            if u.val < 340 then
              if u.val < 337 then
                if u.val < 335 then
                  ⟨339, by decide⟩
                else
                  if u.val < 336 then ⟨333, by decide⟩ else ⟨335, by decide⟩
              else
                if u.val < 338 then
                  ⟨335, by decide⟩
                else
                  if u.val < 339 then ⟨345, by decide⟩ else ⟨338, by decide⟩
            else
              if u.val < 343 then
                if u.val < 341 then
                  ⟨338, by decide⟩
                else
                  if u.val < 342 then ⟨349, by decide⟩ else ⟨343, by decide⟩
              else
                if u.val < 344 then
                  ⟨341, by decide⟩
                else
                  if u.val < 345 then ⟨343, by decide⟩ else ⟨346, by decide⟩
        else
          if u.val < 358 then
            if u.val < 352 then
              if u.val < 349 then
                if u.val < 347 then
                  ⟨341, by decide⟩
                else
                  if u.val < 348 then ⟨346, by decide⟩ else ⟨356, by decide⟩
              else
                if u.val < 350 then
                  ⟨350, by decide⟩
                else
                  if u.val < 351 then ⟨348, by decide⟩ else ⟨350, by decide⟩
            else
              if u.val < 355 then
                if u.val < 353 then
                  ⟨353, by decide⟩
                else
                  if u.val < 354 then ⟨348, by decide⟩ else ⟨353, by decide⟩
              else
                if u.val < 356 then
                  ⟨1, by decide⟩
                else
                  if u.val < 357 then ⟨358, by decide⟩ else ⟨355, by decide⟩
          else
            if u.val < 364 then
              if u.val < 361 then
                if u.val < 359 then
                  ⟨357, by decide⟩
                else
                  if u.val < 360 then ⟨357, by decide⟩ else ⟨362, by decide⟩
              else
                if u.val < 362 then
                  ⟨356, by decide⟩
                else
                  if u.val < 363 then ⟨359, by decide⟩ else ⟨365, by decide⟩
            else
              if u.val < 367 then
                if u.val < 365 then
                  ⟨355, by decide⟩
                else
                  if u.val < 366 then ⟨364, by decide⟩ else ⟨364, by decide⟩
              else
                if u.val < 368 then
                  ⟨369, by decide⟩
                else
                  if u.val < 369 then ⟨363, by decide⟩ else ⟨366, by decide⟩

def bfsDepth (u : Fin 370) : ℕ :=
  if u.val < 185 then
    if u.val < 92 then
      if u.val < 46 then
        if u.val < 23 then
          if u.val < 11 then
            if u.val < 5 then
              if u.val < 2 then
                if u.val < 1 then 0 else 3
              else
                if u.val < 3 then
                  1
                else
                  if u.val < 4 then 2 else 2
            else
              if u.val < 8 then
                if u.val < 6 then
                  4
                else
                  if u.val < 7 then 4 else 3
              else
                if u.val < 9 then
                  3
                else
                  if u.val < 10 then 1 else 2
          else
            if u.val < 17 then
              if u.val < 14 then
                if u.val < 12 then
                  2
                else
                  if u.val < 13 then 4 else 4
              else
                if u.val < 15 then
                  3
                else
                  if u.val < 16 then 6 else 4
            else
              if u.val < 20 then
                if u.val < 18 then
                  5
                else
                  if u.val < 19 then 5 else 7
              else
                if u.val < 21 then
                  7
                else
                  if u.val < 22 then 6 else 10
        else
          if u.val < 34 then
            if u.val < 28 then
              if u.val < 25 then
                if u.val < 24 then 7 else 9
              else
                if u.val < 26 then
                  8
                else
                  if u.val < 27 then 9 else 9
            else
              if u.val < 31 then
                if u.val < 29 then
                  8
                else
                  if u.val < 30 then 9 else 12
              else
                if u.val < 32 then
                  11
                else
                  if u.val < 33 then 12 else 12
          else
            if u.val < 40 then
              if u.val < 37 then
                if u.val < 35 then
                  10
                else
                  if u.val < 36 then 11 else 11
              else
                if u.val < 38 then
                  14
                else
                  if u.val < 39 then 11 else 13
            else
              if u.val < 43 then
                if u.val < 41 then
                  12
                else
                  if u.val < 42 then 13 else 13
              else
                if u.val < 44 then
                  12
                else
                  if u.val < 45 then 13 else 16
      else
        if u.val < 69 then
          if u.val < 57 then
            if u.val < 51 then
              if u.val < 48 then
                if u.val < 47 then 15 else 16
              else
                if u.val < 49 then
                  16
                else
                  if u.val < 50 then 14 else 15
            else
              if u.val < 54 then
                if u.val < 52 then
                  15
                else
                  if u.val < 53 then 15 else 17
              else
                if u.val < 55 then
                  16
                else
                  if u.val < 56 then 17 else 16
          else
            if u.val < 63 then
              if u.val < 60 then
                if u.val < 58 then
                  16
                else
                  if u.val < 59 then 17 else 12
              else
                if u.val < 61 then
                  14
                else
                  if u.val < 62 then 13 else 14
            else
              if u.val < 66 then
                if u.val < 64 then
                  14
                else
                  if u.val < 65 then 12 else 13
              else
                if u.val < 67 then
                  13
                else
                  if u.val < 68 then 9 else 11
        else
          if u.val < 80 then
            if u.val < 74 then
              if u.val < 71 then
                if u.val < 70 then 10 else 11
              else
                if u.val < 72 then
                  11
                else
                  if u.val < 73 then 10 else 11
            else
              if u.val < 77 then
                if u.val < 75 then
                  16
                else
                  if u.val < 76 then 13 else 15
              else
                if u.val < 78 then
                  14
                else
                  if u.val < 79 then 15 else 15
          else
            if u.val < 86 then
              if u.val < 83 then
                if u.val < 81 then
                  14
                else
                  if u.val < 82 then 15 else 15
              else
                if u.val < 84 then
                  17
                else
                  if u.val < 85 then 16 else 17
            else
              if u.val < 89 then
                if u.val < 87 then
                  16
                else
                  if u.val < 88 then 16 else 17
              else
                if u.val < 90 then
                  13
                else
                  if u.val < 91 then 14 else 14
    else
      if u.val < 138 then
        if u.val < 115 then
          if u.val < 103 then
            if u.val < 97 then
              if u.val < 94 then
                if u.val < 93 then 13 else 11
              else
                if u.val < 95 then
                  12
                else
                  if u.val < 96 then 12 else 17
            else
              if u.val < 100 then
                if u.val < 98 then
                  14
                else
                  if u.val < 99 then 16 else 15
              else
                if u.val < 101 then
                  16
                else
                  if u.val < 102 then 16 else 15
          else
            if u.val < 109 then
              if u.val < 106 then
                if u.val < 104 then
                  16
                else
                  if u.val < 105 then 14 else 16
              else
                if u.val < 107 then
                  15
                else
                  if u.val < 108 then 16 else 16
            else
              if u.val < 112 then
                if u.val < 110 then
                  15
                else
                  if u.val < 111 then 16 else 13
              else
                if u.val < 113 then
                  16
                else
                  if u.val < 114 then 14 else 15
        else
          if u.val < 126 then
            if u.val < 120 then
              if u.val < 117 then
                if u.val < 116 then 15 else 17
              else
                if u.val < 118 then
                  17
                else
                  if u.val < 119 then 16 else 16
            else
              if u.val < 123 then
                if u.val < 121 then
                  14
                else
                  if u.val < 122 then 15 else 15
              else
                if u.val < 124 then
                  17
                else
                  if u.val < 125 then 17 else 16
          else
            if u.val < 132 then
              if u.val < 129 then
                if u.val < 127 then
                  16
                else
                  if u.val < 128 then 17 else 17
              else
                if u.val < 130 then
                  17
                else
                  if u.val < 131 then 15 else 16
            else
              if u.val < 135 then
                if u.val < 133 then
                  16
                else
                  if u.val < 134 then 12 else 15
              else
                if u.val < 136 then
                  13
                else
                  if u.val < 137 then 14 else 14
      else
        if u.val < 161 then
          if u.val < 149 then
            if u.val < 143 then
              if u.val < 140 then
                if u.val < 139 then 16 else 16
              else
                if u.val < 141 then
                  15
                else
                  if u.val < 142 then 15 else 13
            else
              if u.val < 146 then
                if u.val < 144 then
                  14
                else
                  if u.val < 145 then 14 else 16
              else
                if u.val < 147 then
                  16
                else
                  if u.val < 148 then 15 else 8
          else
            if u.val < 155 then
              if u.val < 152 then
                if u.val < 150 then
                  11
                else
                  if u.val < 151 then 9 else 10
              else
                if u.val < 153 then
                  10
                else
                  if u.val < 154 then 12 else 12
            else
              if u.val < 158 then
                if u.val < 156 then
                  11
                else
                  if u.val < 157 then 11 else 9
              else
                if u.val < 159 then
                  10
                else
                  if u.val < 160 then 10 else 12
        else
          if u.val < 173 then
            if u.val < 167 then
              if u.val < 164 then
                if u.val < 162 then
                  12
                else
                  if u.val < 163 then 11 else 14
              else
                if u.val < 165 then
                  12
                else
                  if u.val < 166 then 13 else 13
            else
              if u.val < 170 then
                if u.val < 168 then
                  15
                else
                  if u.val < 169 then 15 else 14
              else
                if u.val < 171 then
                  16
                else
                  if u.val < 172 then 15 else 17
          else
            if u.val < 179 then
              if u.val < 176 then
                if u.val < 174 then
                  16
                else
                  if u.val < 175 then 17 else 17
              else
                if u.val < 177 then
                  16
                else
                  if u.val < 178 then 17 else 16
            else
              if u.val < 182 then
                if u.val < 180 then
                  17
                else
                  if u.val < 181 then 17 else 18
              else
                if u.val < 183 then
                  18
                else
                  if u.val < 184 then 17 else 18
  else
    if u.val < 277 then
      if u.val < 231 then
        if u.val < 208 then
          if u.val < 196 then
            if u.val < 190 then
              if u.val < 187 then
                if u.val < 186 then 13 else 15
              else
                if u.val < 188 then
                  14
                else
                  if u.val < 189 then 15 else 15
            else
              if u.val < 193 then
                if u.val < 191 then
                  13
                else
                  if u.val < 192 then 14 else 14
              else
                if u.val < 194 then
                  10
                else
                  if u.val < 195 then 12 else 11
          else
            if u.val < 202 then
              if u.val < 199 then
                if u.val < 197 then
                  12
                else
                  if u.val < 198 then 12 else 11
              else
                if u.val < 200 then
                  12
                else
                  if u.val < 201 then 7 else 9
            else
              if u.val < 205 then
                if u.val < 203 then
                  8
                else
                  if u.val < 204 then 9 else 9
              else
                if u.val < 206 then
                  8
                else
                  if u.val < 207 then 9 else 4
        else
          if u.val < 219 then
            if u.val < 213 then
              if u.val < 210 then
                if u.val < 209 then 6 else 5
              else
                if u.val < 211 then
                  6
                else
                  if u.val < 212 then 6 else 4
            else
              if u.val < 216 then
                if u.val < 214 then
                  5
                else
                  if u.val < 215 then 5 else 1
              else
                if u.val < 217 then
                  3
                else
                  if u.val < 218 then 2 else 3
          else
            if u.val < 225 then
              if u.val < 222 then
                if u.val < 220 then
                  3
                else
                  if u.val < 221 then 2 else 3
              else
                if u.val < 223 then
                  8
                else
                  if u.val < 224 then 5 else 7
            else
              if u.val < 228 then
                if u.val < 226 then
                  6
                else
                  if u.val < 227 then 7 else 7
              else
                if u.val < 229 then
                  6
                else
                  if u.val < 230 then 7 else 10
      else
        if u.val < 254 then
          if u.val < 242 then
            if u.val < 236 then
              if u.val < 233 then
                if u.val < 232 then 9 else 10
              else
                if u.val < 234 then
                  10
                else
                  if u.val < 235 then 8 else 9
            else
              if u.val < 239 then
                if u.val < 237 then
                  9
                else
                  if u.val < 238 then 13 else 11
              else
                if u.val < 240 then
                  12
                else
                  if u.val < 241 then 12 else 14
          else
            if u.val < 248 then
              if u.val < 245 then
                if u.val < 243 then
                  14
                else
                  if u.val < 244 then 13 else 17
              else
                if u.val < 246 then
                  14
                else
                  if u.val < 247 then 16 else 15
            else
              if u.val < 251 then
                if u.val < 249 then
                  16
                else
                  if u.val < 250 then 16 else 15
              else
                if u.val < 252 then
                  16
                else
                  if u.val < 253 then 15 else 17
        else
          if u.val < 265 then
            if u.val < 259 then
              if u.val < 256 then
                if u.val < 255 then 16 else 17
              else
                if u.val < 257 then
                  17
                else
                  if u.val < 258 then 16 else 17
            else
              if u.val < 262 then
                if u.val < 260 then
                  15
                else
                  if u.val < 261 then 17 else 16
              else
                if u.val < 263 then
                  17
                else
                  if u.val < 264 then 17 else 15
          else
            if u.val < 271 then
              if u.val < 268 then
                if u.val < 266 then
                  16
                else
                  if u.val < 267 then 16 else 12
              else
                if u.val < 269 then
                  14
                else
                  if u.val < 270 then 13 else 14
            else
              if u.val < 274 then
                if u.val < 272 then
                  14
                else
                  if u.val < 273 then 13 else 14
              else
                if u.val < 275 then
                  10
                else
                  if u.val < 276 then 11 else 11
    else
      if u.val < 323 then
        if u.val < 300 then
          if u.val < 288 then
            if u.val < 282 then
              if u.val < 279 then
                if u.val < 278 then 10 else 8
              else
                if u.val < 280 then
                  9
                else
                  if u.val < 281 then 9 else 14
            else
              if u.val < 285 then
                if u.val < 283 then
                  11
                else
                  if u.val < 284 then 13 else 12
              else
                if u.val < 286 then
                  13
                else
                  if u.val < 287 then 13 else 12
          else
            if u.val < 294 then
              if u.val < 291 then
                if u.val < 289 then
                  13
                else
                  if u.val < 290 then 16 else 15
              else
                if u.val < 292 then
                  16
                else
                  if u.val < 293 then 16 else 14
            else
              if u.val < 297 then
                if u.val < 295 then
                  15
                else
                  if u.val < 296 then 15 else 16
              else
                if u.val < 298 then
                  15
                else
                  if u.val < 299 then 17 else 16
        else
          if u.val < 311 then
            if u.val < 305 then
              if u.val < 302 then
                if u.val < 301 then 17 else 17
              else
                if u.val < 303 then
                  16
                else
                  if u.val < 304 then 17 else 14
            else
              if u.val < 308 then
                if u.val < 306 then
                  16
                else
                  if u.val < 307 then 15 else 16
              else
                if u.val < 309 then
                  16
                else
                  if u.val < 310 then 15 else 16
          else
            if u.val < 317 then
              if u.val < 314 then
                if u.val < 312 then
                  12
                else
                  if u.val < 313 then 13 else 13
              else
                if u.val < 315 then
                  12
                else
                  if u.val < 316 then 10 else 11
            else
              if u.val < 320 then
                if u.val < 318 then
                  11
                else
                  if u.val < 319 then 16 else 13
              else
                if u.val < 321 then
                  15
                else
                  if u.val < 322 then 14 else 15
      else
        if u.val < 346 then
          if u.val < 334 then
            if u.val < 328 then
              if u.val < 325 then
                if u.val < 324 then 15 else 14
              else
                if u.val < 326 then
                  15
                else
                  if u.val < 327 then 15 else 17
            else
              if u.val < 331 then
                if u.val < 329 then
                  16
                else
                  if u.val < 330 then 17 else 16
              else
                if u.val < 332 then
                  16
                else
                  if u.val < 333 then 17 else 14
          else
            if u.val < 340 then
              if u.val < 337 then
                if u.val < 335 then
                  16
                else
                  if u.val < 336 then 15 else 16
              else
                if u.val < 338 then
                  16
                else
                  if u.val < 339 then 14 else 15
            else
              if u.val < 343 then
                if u.val < 341 then
                  15
                else
                  if u.val < 342 then 11 else 13
              else
                if u.val < 344 then
                  12
                else
                  if u.val < 345 then 13 else 13
        else
          if u.val < 358 then
            if u.val < 352 then
              if u.val < 349 then
                if u.val < 347 then
                  12
                else
                  if u.val < 348 then 13 else 8
              else
                if u.val < 350 then
                  10
                else
                  if u.val < 351 then 9 else 10
            else
              if u.val < 355 then
                if u.val < 353 then
                  10
                else
                  if u.val < 354 then 9 else 10
              else
                if u.val < 356 then
                  4
                else
                  if u.val < 357 then 7 else 5
          else
            if u.val < 364 then
              if u.val < 361 then
                if u.val < 359 then
                  6
                else
                  if u.val < 360 then 6 else 8
              else
                if u.val < 362 then
                  8
                else
                  if u.val < 363 then 7 else 7
            else
              if u.val < 367 then
                if u.val < 365 then
                  5
                else
                  if u.val < 366 then 6 else 6
              else
                if u.val < 368 then
                  8
                else
                  if u.val < 369 then 8 else 7

private lemma bfs_root_of_depth_zero : ∀ u : Fin 370, bfsDepth u = 0 → u = ⟨0, by decide⟩ := by decide
private lemma bfs_parent_step : ∀ u : Fin 370, bfsDepth u ≠ 0 → adjBool u (bfsParent u) = true ∧ bfsDepth (bfsParent u) < bfsDepth u := by decide

private lemma reachable_to_zero (u : Fin 370) : deVallibusF5_370.Reachable u ⟨0, by decide⟩ := by
  suffices ∀ d : ℕ, ∀ v : Fin 370, bfsDepth v = d → deVallibusF5_370.Reachable v ⟨0, by decide⟩ from this (bfsDepth u) u rfl
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro v hv
    by_cases h0 : d = 0
    · subst h0; rw [bfs_root_of_depth_zero v hv]
    · have hne : bfsDepth v ≠ 0 := by omega
      obtain ⟨hadj, hlt⟩ := bfs_parent_step v hne
      have hreach : deVallibusF5_370.Reachable (bfsParent v) ⟨0, by decide⟩ := ih (bfsDepth (bfsParent v)) (by omega) (bfsParent v) rfl
      exact (SimpleGraph.Adj.reachable hadj).trans hreach

theorem deVallibusF5_370_connected : deVallibusF5_370.Connected where
  preconnected u v := (reachable_to_zero u).trans (reachable_to_zero v).symm
  nonempty := ⟨⟨0, by decide⟩⟩

/-! ## Section 4. Exact Forbidden-Cycle Absence (`{4,8,16,32}`) -/

private lemma walk_length_ge_potential {V : Type*} {G : SimpleGraph V}
    (P : V → Prop) (f : V → ℕ)
    (hf : ∀ x y : V, G.Adj x y → P x → P y → f y ≤ f x + 1) :
    ∀ {u v : V} (w : G.Walk u v), (∀ z ∈ w.support, P z) → f v ≤ f u + w.length
  | _, _, .nil, _ => by simp
  | u, v, .cons (v := y) h w, hP => by
    have hPu : P u := hP u (by simp)
    have hPw : ∀ z ∈ w.support, P z := fun z hz => hP z (by simp [hz])
    have hPy : P y := hPw y (Walk.start_mem_support w)
    have hstep := hf u y h hPu hPy
    have hrest := walk_length_ge_potential P f hf w hPw
    simp only [Walk.length_cons]; omega

private lemma no_common_other_neighbor : ∀ (a : Fin 370) (i j k : Fin 3), i ≠ k → rot (rot a i) j ≠ a → adjBool (rot (rot a i) j) (rot a k) = false := by decide

theorem deVallibusF5_370_no_C4 : ∀ (u : Fin 370) (p : deVallibusF5_370.Walk u u), p.IsCycle → p.length ≠ 4 := by
  intro u p hp hlen
  match p with
  | .cons h1 (.cons h2 (.cons h3 (.cons h4 .nil))) =>
    rename_i b c d
    have hnodup : [b, c, d, u].Nodup := by simpa using hp.support_nodup
    have hcu : c ≠ u := by intro h; subst h; simp at hnodup
    have hbd : b ≠ d := by intro h; subst h; simp at hnodup
    rcases (adj_iff_exists_rot u b).mp h1 with ⟨i, rfl⟩
    rcases (adj_iff_exists_rot (rot u i) c).mp h2 with ⟨j, rfl⟩
    rcases (adj_iff_exists_rot u d).mp h4.symm with ⟨k, rfl⟩
    have hik : i ≠ k := fun h => hbd (by rw [h])
    have hno := no_common_other_neighbor u i j k hik hcu
    have hcd : adjBool (rot (rot u i) j) (rot u k) = true := h3
    rw [hno] at hcd; exact Bool.false_ne_true hcd
  | .nil => simp at hlen
  | .cons _ .nil => simp at hlen
  | .cons _ (.cons _ .nil) => simp at hlen
  | .cons _ (.cons _ (.cons _ .nil)) => simp at hlen
  | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ _)))) => simp at hlen

/-! ### 4.1 Universal Quotient Graph `Q` (`B = 30`) & 1-Lipschitz Corner Potentials -/

def block (u : Fin 370) : Fin 30 :=
  if u.val < 185 then
    if u.val < 92 then
      if u.val < 46 then
        if u.val < 23 then
          if u.val < 11 then
            if u.val < 5 then
              if u.val < 2 then
                if u.val < 1 then ⟨0, by decide⟩ else ⟨0, by decide⟩
              else
                if u.val < 3 then
                  ⟨0, by decide⟩
                else
                  if u.val < 4 then ⟨0, by decide⟩ else ⟨0, by decide⟩
            else
              if u.val < 8 then
                if u.val < 6 then
                  ⟨0, by decide⟩
                else
                  if u.val < 7 then ⟨0, by decide⟩ else ⟨0, by decide⟩
              else
                if u.val < 9 then
                  ⟨0, by decide⟩
                else
                  if u.val < 10 then ⟨0, by decide⟩ else ⟨0, by decide⟩
          else
            if u.val < 17 then
              if u.val < 14 then
                if u.val < 12 then
                  ⟨0, by decide⟩
                else
                  if u.val < 13 then ⟨0, by decide⟩ else ⟨0, by decide⟩
              else
                if u.val < 15 then
                  ⟨0, by decide⟩
                else
                  if u.val < 16 then ⟨1, by decide⟩ else ⟨1, by decide⟩
            else
              if u.val < 20 then
                if u.val < 18 then
                  ⟨1, by decide⟩
                else
                  if u.val < 19 then ⟨1, by decide⟩ else ⟨1, by decide⟩
              else
                if u.val < 21 then
                  ⟨1, by decide⟩
                else
                  if u.val < 22 then ⟨1, by decide⟩ else ⟨2, by decide⟩
        else
          if u.val < 34 then
            if u.val < 28 then
              if u.val < 25 then
                if u.val < 24 then ⟨2, by decide⟩ else ⟨2, by decide⟩
              else
                if u.val < 26 then
                  ⟨2, by decide⟩
                else
                  if u.val < 27 then ⟨2, by decide⟩ else ⟨2, by decide⟩
            else
              if u.val < 31 then
                if u.val < 29 then
                  ⟨2, by decide⟩
                else
                  if u.val < 30 then ⟨2, by decide⟩ else ⟨2, by decide⟩
              else
                if u.val < 32 then
                  ⟨2, by decide⟩
                else
                  if u.val < 33 then ⟨2, by decide⟩ else ⟨2, by decide⟩
          else
            if u.val < 40 then
              if u.val < 37 then
                if u.val < 35 then
                  ⟨2, by decide⟩
                else
                  if u.val < 36 then ⟨2, by decide⟩ else ⟨2, by decide⟩
              else
                if u.val < 38 then
                  ⟨3, by decide⟩
                else
                  if u.val < 39 then ⟨3, by decide⟩ else ⟨3, by decide⟩
            else
              if u.val < 43 then
                if u.val < 41 then
                  ⟨3, by decide⟩
                else
                  if u.val < 42 then ⟨3, by decide⟩ else ⟨3, by decide⟩
              else
                if u.val < 44 then
                  ⟨3, by decide⟩
                else
                  if u.val < 45 then ⟨3, by decide⟩ else ⟨3, by decide⟩
      else
        if u.val < 69 then
          if u.val < 57 then
            if u.val < 51 then
              if u.val < 48 then
                if u.val < 47 then ⟨3, by decide⟩ else ⟨3, by decide⟩
              else
                if u.val < 49 then
                  ⟨3, by decide⟩
                else
                  if u.val < 50 then ⟨3, by decide⟩ else ⟨3, by decide⟩
            else
              if u.val < 54 then
                if u.val < 52 then
                  ⟨3, by decide⟩
                else
                  if u.val < 53 then ⟨4, by decide⟩ else ⟨4, by decide⟩
              else
                if u.val < 55 then
                  ⟨4, by decide⟩
                else
                  if u.val < 56 then ⟨4, by decide⟩ else ⟨4, by decide⟩
          else
            if u.val < 63 then
              if u.val < 60 then
                if u.val < 58 then
                  ⟨4, by decide⟩
                else
                  if u.val < 59 then ⟨4, by decide⟩ else ⟨5, by decide⟩
              else
                if u.val < 61 then
                  ⟨5, by decide⟩
                else
                  if u.val < 62 then ⟨5, by decide⟩ else ⟨5, by decide⟩
            else
              if u.val < 66 then
                if u.val < 64 then
                  ⟨5, by decide⟩
                else
                  if u.val < 65 then ⟨5, by decide⟩ else ⟨5, by decide⟩
              else
                if u.val < 67 then
                  ⟨5, by decide⟩
                else
                  if u.val < 68 then ⟨5, by decide⟩ else ⟨5, by decide⟩
        else
          if u.val < 80 then
            if u.val < 74 then
              if u.val < 71 then
                if u.val < 70 then ⟨5, by decide⟩ else ⟨5, by decide⟩
              else
                if u.val < 72 then
                  ⟨5, by decide⟩
                else
                  if u.val < 73 then ⟨5, by decide⟩ else ⟨5, by decide⟩
            else
              if u.val < 77 then
                if u.val < 75 then
                  ⟨6, by decide⟩
                else
                  if u.val < 76 then ⟨6, by decide⟩ else ⟨6, by decide⟩
              else
                if u.val < 78 then
                  ⟨6, by decide⟩
                else
                  if u.val < 79 then ⟨6, by decide⟩ else ⟨6, by decide⟩
          else
            if u.val < 86 then
              if u.val < 83 then
                if u.val < 81 then
                  ⟨6, by decide⟩
                else
                  if u.val < 82 then ⟨6, by decide⟩ else ⟨6, by decide⟩
              else
                if u.val < 84 then
                  ⟨6, by decide⟩
                else
                  if u.val < 85 then ⟨6, by decide⟩ else ⟨6, by decide⟩
            else
              if u.val < 89 then
                if u.val < 87 then
                  ⟨6, by decide⟩
                else
                  if u.val < 88 then ⟨6, by decide⟩ else ⟨6, by decide⟩
              else
                if u.val < 90 then
                  ⟨7, by decide⟩
                else
                  if u.val < 91 then ⟨7, by decide⟩ else ⟨7, by decide⟩
    else
      if u.val < 138 then
        if u.val < 115 then
          if u.val < 103 then
            if u.val < 97 then
              if u.val < 94 then
                if u.val < 93 then ⟨7, by decide⟩ else ⟨7, by decide⟩
              else
                if u.val < 95 then
                  ⟨7, by decide⟩
                else
                  if u.val < 96 then ⟨7, by decide⟩ else ⟨8, by decide⟩
            else
              if u.val < 100 then
                if u.val < 98 then
                  ⟨8, by decide⟩
                else
                  if u.val < 99 then ⟨8, by decide⟩ else ⟨8, by decide⟩
              else
                if u.val < 101 then
                  ⟨8, by decide⟩
                else
                  if u.val < 102 then ⟨8, by decide⟩ else ⟨8, by decide⟩
          else
            if u.val < 109 then
              if u.val < 106 then
                if u.val < 104 then
                  ⟨8, by decide⟩
                else
                  if u.val < 105 then ⟨8, by decide⟩ else ⟨8, by decide⟩
              else
                if u.val < 107 then
                  ⟨8, by decide⟩
                else
                  if u.val < 108 then ⟨8, by decide⟩ else ⟨8, by decide⟩
            else
              if u.val < 112 then
                if u.val < 110 then
                  ⟨8, by decide⟩
                else
                  if u.val < 111 then ⟨8, by decide⟩ else ⟨9, by decide⟩
              else
                if u.val < 113 then
                  ⟨9, by decide⟩
                else
                  if u.val < 114 then ⟨9, by decide⟩ else ⟨9, by decide⟩
        else
          if u.val < 126 then
            if u.val < 120 then
              if u.val < 117 then
                if u.val < 116 then ⟨9, by decide⟩ else ⟨9, by decide⟩
              else
                if u.val < 118 then
                  ⟨9, by decide⟩
                else
                  if u.val < 119 then ⟨9, by decide⟩ else ⟨9, by decide⟩
            else
              if u.val < 123 then
                if u.val < 121 then
                  ⟨9, by decide⟩
                else
                  if u.val < 122 then ⟨9, by decide⟩ else ⟨9, by decide⟩
              else
                if u.val < 124 then
                  ⟨9, by decide⟩
                else
                  if u.val < 125 then ⟨9, by decide⟩ else ⟨9, by decide⟩
          else
            if u.val < 132 then
              if u.val < 129 then
                if u.val < 127 then
                  ⟨10, by decide⟩
                else
                  if u.val < 128 then ⟨10, by decide⟩ else ⟨10, by decide⟩
              else
                if u.val < 130 then
                  ⟨10, by decide⟩
                else
                  if u.val < 131 then ⟨10, by decide⟩ else ⟨10, by decide⟩
            else
              if u.val < 135 then
                if u.val < 133 then
                  ⟨10, by decide⟩
                else
                  if u.val < 134 then ⟨11, by decide⟩ else ⟨11, by decide⟩
              else
                if u.val < 136 then
                  ⟨11, by decide⟩
                else
                  if u.val < 137 then ⟨11, by decide⟩ else ⟨11, by decide⟩
      else
        if u.val < 161 then
          if u.val < 149 then
            if u.val < 143 then
              if u.val < 140 then
                if u.val < 139 then ⟨11, by decide⟩ else ⟨11, by decide⟩
              else
                if u.val < 141 then
                  ⟨11, by decide⟩
                else
                  if u.val < 142 then ⟨11, by decide⟩ else ⟨11, by decide⟩
            else
              if u.val < 146 then
                if u.val < 144 then
                  ⟨11, by decide⟩
                else
                  if u.val < 145 then ⟨11, by decide⟩ else ⟨11, by decide⟩
              else
                if u.val < 147 then
                  ⟨11, by decide⟩
                else
                  if u.val < 148 then ⟨11, by decide⟩ else ⟨12, by decide⟩
          else
            if u.val < 155 then
              if u.val < 152 then
                if u.val < 150 then
                  ⟨12, by decide⟩
                else
                  if u.val < 151 then ⟨12, by decide⟩ else ⟨12, by decide⟩
              else
                if u.val < 153 then
                  ⟨12, by decide⟩
                else
                  if u.val < 154 then ⟨12, by decide⟩ else ⟨12, by decide⟩
            else
              if u.val < 158 then
                if u.val < 156 then
                  ⟨12, by decide⟩
                else
                  if u.val < 157 then ⟨12, by decide⟩ else ⟨12, by decide⟩
              else
                if u.val < 159 then
                  ⟨12, by decide⟩
                else
                  if u.val < 160 then ⟨12, by decide⟩ else ⟨12, by decide⟩
        else
          if u.val < 173 then
            if u.val < 167 then
              if u.val < 164 then
                if u.val < 162 then
                  ⟨12, by decide⟩
                else
                  if u.val < 163 then ⟨12, by decide⟩ else ⟨13, by decide⟩
              else
                if u.val < 165 then
                  ⟨13, by decide⟩
                else
                  if u.val < 166 then ⟨13, by decide⟩ else ⟨13, by decide⟩
            else
              if u.val < 170 then
                if u.val < 168 then
                  ⟨13, by decide⟩
                else
                  if u.val < 169 then ⟨13, by decide⟩ else ⟨13, by decide⟩
              else
                if u.val < 171 then
                  ⟨14, by decide⟩
                else
                  if u.val < 172 then ⟨14, by decide⟩ else ⟨14, by decide⟩
          else
            if u.val < 179 then
              if u.val < 176 then
                if u.val < 174 then
                  ⟨14, by decide⟩
                else
                  if u.val < 175 then ⟨14, by decide⟩ else ⟨14, by decide⟩
              else
                if u.val < 177 then
                  ⟨14, by decide⟩
                else
                  if u.val < 178 then ⟨14, by decide⟩ else ⟨14, by decide⟩
            else
              if u.val < 182 then
                if u.val < 180 then
                  ⟨14, by decide⟩
                else
                  if u.val < 181 then ⟨14, by decide⟩ else ⟨14, by decide⟩
              else
                if u.val < 183 then
                  ⟨14, by decide⟩
                else
                  if u.val < 184 then ⟨14, by decide⟩ else ⟨14, by decide⟩
  else
    if u.val < 277 then
      if u.val < 231 then
        if u.val < 208 then
          if u.val < 196 then
            if u.val < 190 then
              if u.val < 187 then
                if u.val < 186 then ⟨15, by decide⟩ else ⟨15, by decide⟩
              else
                if u.val < 188 then
                  ⟨15, by decide⟩
                else
                  if u.val < 189 then ⟨15, by decide⟩ else ⟨15, by decide⟩
            else
              if u.val < 193 then
                if u.val < 191 then
                  ⟨15, by decide⟩
                else
                  if u.val < 192 then ⟨15, by decide⟩ else ⟨15, by decide⟩
              else
                if u.val < 194 then
                  ⟨15, by decide⟩
                else
                  if u.val < 195 then ⟨15, by decide⟩ else ⟨15, by decide⟩
          else
            if u.val < 202 then
              if u.val < 199 then
                if u.val < 197 then
                  ⟨15, by decide⟩
                else
                  if u.val < 198 then ⟨15, by decide⟩ else ⟨15, by decide⟩
              else
                if u.val < 200 then
                  ⟨15, by decide⟩
                else
                  if u.val < 201 then ⟨16, by decide⟩ else ⟨16, by decide⟩
            else
              if u.val < 205 then
                if u.val < 203 then
                  ⟨16, by decide⟩
                else
                  if u.val < 204 then ⟨16, by decide⟩ else ⟨16, by decide⟩
              else
                if u.val < 206 then
                  ⟨16, by decide⟩
                else
                  if u.val < 207 then ⟨16, by decide⟩ else ⟨17, by decide⟩
        else
          if u.val < 219 then
            if u.val < 213 then
              if u.val < 210 then
                if u.val < 209 then ⟨17, by decide⟩ else ⟨17, by decide⟩
              else
                if u.val < 211 then
                  ⟨17, by decide⟩
                else
                  if u.val < 212 then ⟨17, by decide⟩ else ⟨17, by decide⟩
            else
              if u.val < 216 then
                if u.val < 214 then
                  ⟨17, by decide⟩
                else
                  if u.val < 215 then ⟨17, by decide⟩ else ⟨17, by decide⟩
              else
                if u.val < 217 then
                  ⟨17, by decide⟩
                else
                  if u.val < 218 then ⟨17, by decide⟩ else ⟨17, by decide⟩
          else
            if u.val < 225 then
              if u.val < 222 then
                if u.val < 220 then
                  ⟨17, by decide⟩
                else
                  if u.val < 221 then ⟨17, by decide⟩ else ⟨17, by decide⟩
              else
                if u.val < 223 then
                  ⟨18, by decide⟩
                else
                  if u.val < 224 then ⟨18, by decide⟩ else ⟨18, by decide⟩
            else
              if u.val < 228 then
                if u.val < 226 then
                  ⟨18, by decide⟩
                else
                  if u.val < 227 then ⟨18, by decide⟩ else ⟨18, by decide⟩
              else
                if u.val < 229 then
                  ⟨18, by decide⟩
                else
                  if u.val < 230 then ⟨18, by decide⟩ else ⟨18, by decide⟩
      else
        if u.val < 254 then
          if u.val < 242 then
            if u.val < 236 then
              if u.val < 233 then
                if u.val < 232 then ⟨18, by decide⟩ else ⟨18, by decide⟩
              else
                if u.val < 234 then
                  ⟨18, by decide⟩
                else
                  if u.val < 235 then ⟨18, by decide⟩ else ⟨18, by decide⟩
            else
              if u.val < 239 then
                if u.val < 237 then
                  ⟨18, by decide⟩
                else
                  if u.val < 238 then ⟨19, by decide⟩ else ⟨19, by decide⟩
              else
                if u.val < 240 then
                  ⟨19, by decide⟩
                else
                  if u.val < 241 then ⟨19, by decide⟩ else ⟨19, by decide⟩
          else
            if u.val < 248 then
              if u.val < 245 then
                if u.val < 243 then
                  ⟨19, by decide⟩
                else
                  if u.val < 244 then ⟨19, by decide⟩ else ⟨20, by decide⟩
              else
                if u.val < 246 then
                  ⟨20, by decide⟩
                else
                  if u.val < 247 then ⟨20, by decide⟩ else ⟨20, by decide⟩
            else
              if u.val < 251 then
                if u.val < 249 then
                  ⟨20, by decide⟩
                else
                  if u.val < 250 then ⟨20, by decide⟩ else ⟨20, by decide⟩
              else
                if u.val < 252 then
                  ⟨20, by decide⟩
                else
                  if u.val < 253 then ⟨20, by decide⟩ else ⟨20, by decide⟩
        else
          if u.val < 265 then
            if u.val < 259 then
              if u.val < 256 then
                if u.val < 255 then ⟨20, by decide⟩ else ⟨20, by decide⟩
              else
                if u.val < 257 then
                  ⟨20, by decide⟩
                else
                  if u.val < 258 then ⟨20, by decide⟩ else ⟨20, by decide⟩
            else
              if u.val < 262 then
                if u.val < 260 then
                  ⟨21, by decide⟩
                else
                  if u.val < 261 then ⟨21, by decide⟩ else ⟨21, by decide⟩
              else
                if u.val < 263 then
                  ⟨21, by decide⟩
                else
                  if u.val < 264 then ⟨21, by decide⟩ else ⟨21, by decide⟩
          else
            if u.val < 271 then
              if u.val < 268 then
                if u.val < 266 then
                  ⟨21, by decide⟩
                else
                  if u.val < 267 then ⟨21, by decide⟩ else ⟨21, by decide⟩
              else
                if u.val < 269 then
                  ⟨21, by decide⟩
                else
                  if u.val < 270 then ⟨21, by decide⟩ else ⟨21, by decide⟩
            else
              if u.val < 274 then
                if u.val < 272 then
                  ⟨21, by decide⟩
                else
                  if u.val < 273 then ⟨21, by decide⟩ else ⟨21, by decide⟩
              else
                if u.val < 275 then
                  ⟨22, by decide⟩
                else
                  if u.val < 276 then ⟨22, by decide⟩ else ⟨22, by decide⟩
    else
      if u.val < 323 then
        if u.val < 300 then
          if u.val < 288 then
            if u.val < 282 then
              if u.val < 279 then
                if u.val < 278 then ⟨22, by decide⟩ else ⟨22, by decide⟩
              else
                if u.val < 280 then
                  ⟨22, by decide⟩
                else
                  if u.val < 281 then ⟨22, by decide⟩ else ⟨23, by decide⟩
            else
              if u.val < 285 then
                if u.val < 283 then
                  ⟨23, by decide⟩
                else
                  if u.val < 284 then ⟨23, by decide⟩ else ⟨23, by decide⟩
              else
                if u.val < 286 then
                  ⟨23, by decide⟩
                else
                  if u.val < 287 then ⟨23, by decide⟩ else ⟨23, by decide⟩
          else
            if u.val < 294 then
              if u.val < 291 then
                if u.val < 289 then
                  ⟨23, by decide⟩
                else
                  if u.val < 290 then ⟨23, by decide⟩ else ⟨23, by decide⟩
              else
                if u.val < 292 then
                  ⟨23, by decide⟩
                else
                  if u.val < 293 then ⟨23, by decide⟩ else ⟨23, by decide⟩
            else
              if u.val < 297 then
                if u.val < 295 then
                  ⟨23, by decide⟩
                else
                  if u.val < 296 then ⟨23, by decide⟩ else ⟨24, by decide⟩
              else
                if u.val < 298 then
                  ⟨24, by decide⟩
                else
                  if u.val < 299 then ⟨24, by decide⟩ else ⟨24, by decide⟩
        else
          if u.val < 311 then
            if u.val < 305 then
              if u.val < 302 then
                if u.val < 301 then ⟨24, by decide⟩ else ⟨24, by decide⟩
              else
                if u.val < 303 then
                  ⟨24, by decide⟩
                else
                  if u.val < 304 then ⟨24, by decide⟩ else ⟨24, by decide⟩
            else
              if u.val < 308 then
                if u.val < 306 then
                  ⟨24, by decide⟩
                else
                  if u.val < 307 then ⟨24, by decide⟩ else ⟨24, by decide⟩
              else
                if u.val < 309 then
                  ⟨24, by decide⟩
                else
                  if u.val < 310 then ⟨24, by decide⟩ else ⟨24, by decide⟩
          else
            if u.val < 317 then
              if u.val < 314 then
                if u.val < 312 then
                  ⟨25, by decide⟩
                else
                  if u.val < 313 then ⟨25, by decide⟩ else ⟨25, by decide⟩
              else
                if u.val < 315 then
                  ⟨25, by decide⟩
                else
                  if u.val < 316 then ⟨25, by decide⟩ else ⟨25, by decide⟩
            else
              if u.val < 320 then
                if u.val < 318 then
                  ⟨25, by decide⟩
                else
                  if u.val < 319 then ⟨26, by decide⟩ else ⟨26, by decide⟩
              else
                if u.val < 321 then
                  ⟨26, by decide⟩
                else
                  if u.val < 322 then ⟨26, by decide⟩ else ⟨26, by decide⟩
      else
        if u.val < 346 then
          if u.val < 334 then
            if u.val < 328 then
              if u.val < 325 then
                if u.val < 324 then ⟨26, by decide⟩ else ⟨26, by decide⟩
              else
                if u.val < 326 then
                  ⟨26, by decide⟩
                else
                  if u.val < 327 then ⟨26, by decide⟩ else ⟨26, by decide⟩
            else
              if u.val < 331 then
                if u.val < 329 then
                  ⟨26, by decide⟩
                else
                  if u.val < 330 then ⟨26, by decide⟩ else ⟨26, by decide⟩
              else
                if u.val < 332 then
                  ⟨26, by decide⟩
                else
                  if u.val < 333 then ⟨26, by decide⟩ else ⟨27, by decide⟩
          else
            if u.val < 340 then
              if u.val < 337 then
                if u.val < 335 then
                  ⟨27, by decide⟩
                else
                  if u.val < 336 then ⟨27, by decide⟩ else ⟨27, by decide⟩
              else
                if u.val < 338 then
                  ⟨27, by decide⟩
                else
                  if u.val < 339 then ⟨27, by decide⟩ else ⟨27, by decide⟩
            else
              if u.val < 343 then
                if u.val < 341 then
                  ⟨27, by decide⟩
                else
                  if u.val < 342 then ⟨27, by decide⟩ else ⟨27, by decide⟩
              else
                if u.val < 344 then
                  ⟨27, by decide⟩
                else
                  if u.val < 345 then ⟨27, by decide⟩ else ⟨27, by decide⟩
        else
          if u.val < 358 then
            if u.val < 352 then
              if u.val < 349 then
                if u.val < 347 then
                  ⟨27, by decide⟩
                else
                  if u.val < 348 then ⟨27, by decide⟩ else ⟨28, by decide⟩
              else
                if u.val < 350 then
                  ⟨28, by decide⟩
                else
                  if u.val < 351 then ⟨28, by decide⟩ else ⟨28, by decide⟩
            else
              if u.val < 355 then
                if u.val < 353 then
                  ⟨28, by decide⟩
                else
                  if u.val < 354 then ⟨28, by decide⟩ else ⟨28, by decide⟩
              else
                if u.val < 356 then
                  ⟨29, by decide⟩
                else
                  if u.val < 357 then ⟨29, by decide⟩ else ⟨29, by decide⟩
          else
            if u.val < 364 then
              if u.val < 361 then
                if u.val < 359 then
                  ⟨29, by decide⟩
                else
                  if u.val < 360 then ⟨29, by decide⟩ else ⟨29, by decide⟩
              else
                if u.val < 362 then
                  ⟨29, by decide⟩
                else
                  if u.val < 363 then ⟨29, by decide⟩ else ⟨29, by decide⟩
            else
              if u.val < 367 then
                if u.val < 365 then
                  ⟨29, by decide⟩
                else
                  if u.val < 366 then ⟨29, by decide⟩ else ⟨29, by decide⟩
              else
                if u.val < 368 then
                  ⟨29, by decide⟩
                else
                  if u.val < 369 then ⟨29, by decide⟩ else ⟨29, by decide⟩

def blockCard (b : Fin 30) : ℕ :=
  if b.val < 15 then
    if b.val < 7 then
      if b.val < 3 then
        if b.val < 1 then
          15
        else
          if b.val < 2 then 7 else 15
      else
        if b.val < 5 then
          if b.val < 4 then 15 else 7
        else
          if b.val < 6 then 15 else 15
    else
      if b.val < 11 then
        if b.val < 9 then
          if b.val < 8 then 7 else 15
        else
          if b.val < 10 then 15 else 7
      else
        if b.val < 13 then
          if b.val < 12 then 15 else 15
        else
          if b.val < 14 then 7 else 15
  else
    if b.val < 22 then
      if b.val < 18 then
        if b.val < 16 then
          15
        else
          if b.val < 17 then 7 else 15
      else
        if b.val < 20 then
          if b.val < 19 then 15 else 7
        else
          if b.val < 21 then 15 else 15
    else
      if b.val < 26 then
        if b.val < 24 then
          if b.val < 23 then 7 else 15
        else
          if b.val < 25 then 15 else 7
      else
        if b.val < 28 then
          if b.val < 27 then 15 else 15
        else
          if b.val < 29 then 7 else 15

def baseRotTriple (b : Fin 30) : Fin 30 × Fin 30 × Fin 30 :=
  if b.val < 15 then
    if b.val < 7 then
      if b.val < 3 then
        if b.val < 1 then
          (⟨1, by decide⟩, ⟨17, by decide⟩, ⟨29, by decide⟩)
        else
          if b.val < 2 then (⟨0, by decide⟩, ⟨2, by decide⟩, ⟨22, by decide⟩) else (⟨1, by decide⟩, ⟨3, by decide⟩, ⟨9, by decide⟩)
      else
        if b.val < 5 then
          if b.val < 4 then (⟨2, by decide⟩, ⟨4, by decide⟩, ⟨26, by decide⟩) else (⟨3, by decide⟩, ⟨5, by decide⟩, ⟨13, by decide⟩)
        else
          if b.val < 6 then (⟨4, by decide⟩, ⟨6, by decide⟩, ⟨18, by decide⟩) else (⟨5, by decide⟩, ⟨7, by decide⟩, ⟨23, by decide⟩)
    else
      if b.val < 11 then
        if b.val < 9 then
          if b.val < 8 then (⟨6, by decide⟩, ⟨8, by decide⟩, ⟨28, by decide⟩) else (⟨7, by decide⟩, ⟨9, by decide⟩, ⟨15, by decide⟩)
        else
          if b.val < 10 then (⟨2, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩) else (⟨9, by decide⟩, ⟨11, by decide⟩, ⟨19, by decide⟩)
      else
        if b.val < 13 then
          if b.val < 12 then (⟨10, by decide⟩, ⟨12, by decide⟩, ⟨24, by decide⟩) else (⟨11, by decide⟩, ⟨13, by decide⟩, ⟨29, by decide⟩)
        else
          if b.val < 14 then (⟨4, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩) else (⟨13, by decide⟩, ⟨15, by decide⟩, ⟨21, by decide⟩)
  else
    if b.val < 22 then
      if b.val < 18 then
        if b.val < 16 then
          (⟨8, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩)
        else
          if b.val < 17 then (⟨15, by decide⟩, ⟨17, by decide⟩, ⟨25, by decide⟩) else (⟨0, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩)
      else
        if b.val < 20 then
          if b.val < 19 then (⟨5, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩) else (⟨10, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩)
        else
          if b.val < 21 then (⟨19, by decide⟩, ⟨21, by decide⟩, ⟨27, by decide⟩) else (⟨14, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩)
    else
      if b.val < 26 then
        if b.val < 24 then
          if b.val < 23 then (⟨1, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩) else (⟨6, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩)
        else
          if b.val < 25 then (⟨11, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩) else (⟨16, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩)
      else
        if b.val < 28 then
          if b.val < 27 then (⟨3, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩) else (⟨20, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩)
        else
          if b.val < 29 then (⟨7, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩) else (⟨0, by decide⟩, ⟨12, by decide⟩, ⟨28, by decide⟩)

def baseRot (b : Fin 30) (i : Fin 3) : Fin 30 :=
  match i with
  | ⟨0, _⟩ => (baseRotTriple b).1
  | ⟨1, _⟩ => (baseRotTriple b).2.1
  | ⟨2, _⟩ => (baseRotTriple b).2.2

def baseAdj (a b : Fin 30) : Bool :=
  let r := baseRotTriple a
  (r.1 == b) || (r.2.1 == b) || (r.2.2 == b)

def port (b nb : Fin 30) : Fin 370 :=
  match b, nb with
  | ⟨0, _⟩, ⟨1, _⟩ => ⟨8, by decide⟩
  | ⟨0, _⟩, ⟨17, _⟩ => ⟨0, by decide⟩
  | ⟨0, _⟩, ⟨29, _⟩ => ⟨1, by decide⟩
  | ⟨1, _⟩, ⟨0, _⟩ => ⟨16, by decide⟩
  | ⟨1, _⟩, ⟨2, _⟩ => ⟨15, by decide⟩
  | ⟨1, _⟩, ⟨22, _⟩ => ⟨19, by decide⟩
  | ⟨2, _⟩, ⟨1, _⟩ => ⟨23, by decide⟩
  | ⟨2, _⟩, ⟨3, _⟩ => ⟨22, by decide⟩
  | ⟨2, _⟩, ⟨9, _⟩ => ⟨30, by decide⟩
  | ⟨3, _⟩, ⟨2, _⟩ => ⟨38, by decide⟩
  | ⟨3, _⟩, ⟨4, _⟩ => ⟨45, by decide⟩
  | ⟨3, _⟩, ⟨26, _⟩ => ⟨37, by decide⟩
  | ⟨4, _⟩, ⟨3, _⟩ => ⟨53, by decide⟩
  | ⟨4, _⟩, ⟨5, _⟩ => ⟨52, by decide⟩
  | ⟨4, _⟩, ⟨13, _⟩ => ⟨56, by decide⟩
  | ⟨5, _⟩, ⟨4, _⟩ => ⟨60, by decide⟩
  | ⟨5, _⟩, ⟨6, _⟩ => ⟨59, by decide⟩
  | ⟨5, _⟩, ⟨18, _⟩ => ⟨67, by decide⟩
  | ⟨6, _⟩, ⟨5, _⟩ => ⟨75, by decide⟩
  | ⟨6, _⟩, ⟨7, _⟩ => ⟨82, by decide⟩
  | ⟨6, _⟩, ⟨23, _⟩ => ⟨74, by decide⟩
  | ⟨7, _⟩, ⟨6, _⟩ => ⟨90, by decide⟩
  | ⟨7, _⟩, ⟨8, _⟩ => ⟨89, by decide⟩
  | ⟨7, _⟩, ⟨28, _⟩ => ⟨93, by decide⟩
  | ⟨8, _⟩, ⟨7, _⟩ => ⟨97, by decide⟩
  | ⟨8, _⟩, ⟨9, _⟩ => ⟨96, by decide⟩
  | ⟨8, _⟩, ⟨15, _⟩ => ⟨104, by decide⟩
  | ⟨9, _⟩, ⟨2, _⟩ => ⟨111, by decide⟩
  | ⟨9, _⟩, ⟨8, _⟩ => ⟨112, by decide⟩
  | ⟨9, _⟩, ⟨10, _⟩ => ⟨119, by decide⟩
  | ⟨10, _⟩, ⟨9, _⟩ => ⟨127, by decide⟩
  | ⟨10, _⟩, ⟨11, _⟩ => ⟨126, by decide⟩
  | ⟨10, _⟩, ⟨19, _⟩ => ⟨130, by decide⟩
  | ⟨11, _⟩, ⟨10, _⟩ => ⟨134, by decide⟩
  | ⟨11, _⟩, ⟨12, _⟩ => ⟨133, by decide⟩
  | ⟨11, _⟩, ⟨24, _⟩ => ⟨141, by decide⟩
  | ⟨12, _⟩, ⟨11, _⟩ => ⟨149, by decide⟩
  | ⟨12, _⟩, ⟨13, _⟩ => ⟨156, by decide⟩
  | ⟨12, _⟩, ⟨29, _⟩ => ⟨148, by decide⟩
  | ⟨13, _⟩, ⟨4, _⟩ => ⟨167, by decide⟩
  | ⟨13, _⟩, ⟨12, _⟩ => ⟨164, by decide⟩
  | ⟨13, _⟩, ⟨14, _⟩ => ⟨163, by decide⟩
  | ⟨14, _⟩, ⟨13, _⟩ => ⟨171, by decide⟩
  | ⟨14, _⟩, ⟨15, _⟩ => ⟨170, by decide⟩
  | ⟨14, _⟩, ⟨21, _⟩ => ⟨178, by decide⟩
  | ⟨15, _⟩, ⟨8, _⟩ => ⟨185, by decide⟩
  | ⟨15, _⟩, ⟨14, _⟩ => ⟨186, by decide⟩
  | ⟨15, _⟩, ⟨16, _⟩ => ⟨193, by decide⟩
  | ⟨16, _⟩, ⟨15, _⟩ => ⟨201, by decide⟩
  | ⟨16, _⟩, ⟨17, _⟩ => ⟨200, by decide⟩
  | ⟨16, _⟩, ⟨25, _⟩ => ⟨204, by decide⟩
  | ⟨17, _⟩, ⟨0, _⟩ => ⟨215, by decide⟩
  | ⟨17, _⟩, ⟨16, _⟩ => ⟨208, by decide⟩
  | ⟨17, _⟩, ⟨18, _⟩ => ⟨207, by decide⟩
  | ⟨18, _⟩, ⟨5, _⟩ => ⟨222, by decide⟩
  | ⟨18, _⟩, ⟨17, _⟩ => ⟨223, by decide⟩
  | ⟨18, _⟩, ⟨19, _⟩ => ⟨230, by decide⟩
  | ⟨19, _⟩, ⟨10, _⟩ => ⟨241, by decide⟩
  | ⟨19, _⟩, ⟨18, _⟩ => ⟨238, by decide⟩
  | ⟨19, _⟩, ⟨20, _⟩ => ⟨237, by decide⟩
  | ⟨20, _⟩, ⟨19, _⟩ => ⟨245, by decide⟩
  | ⟨20, _⟩, ⟨21, _⟩ => ⟨244, by decide⟩
  | ⟨20, _⟩, ⟨27, _⟩ => ⟨252, by decide⟩
  | ⟨21, _⟩, ⟨14, _⟩ => ⟨259, by decide⟩
  | ⟨21, _⟩, ⟨20, _⟩ => ⟨260, by decide⟩
  | ⟨21, _⟩, ⟨22, _⟩ => ⟨267, by decide⟩
  | ⟨22, _⟩, ⟨1, _⟩ => ⟨278, by decide⟩
  | ⟨22, _⟩, ⟨21, _⟩ => ⟨275, by decide⟩
  | ⟨22, _⟩, ⟨23, _⟩ => ⟨274, by decide⟩
  | ⟨23, _⟩, ⟨6, _⟩ => ⟨289, by decide⟩
  | ⟨23, _⟩, ⟨22, _⟩ => ⟨282, by decide⟩
  | ⟨23, _⟩, ⟨24, _⟩ => ⟨281, by decide⟩
  | ⟨24, _⟩, ⟨11, _⟩ => ⟨296, by decide⟩
  | ⟨24, _⟩, ⟨23, _⟩ => ⟨297, by decide⟩
  | ⟨24, _⟩, ⟨25, _⟩ => ⟨304, by decide⟩
  | ⟨25, _⟩, ⟨16, _⟩ => ⟨315, by decide⟩
  | ⟨25, _⟩, ⟨24, _⟩ => ⟨312, by decide⟩
  | ⟨25, _⟩, ⟨26, _⟩ => ⟨311, by decide⟩
  | ⟨26, _⟩, ⟨3, _⟩ => ⟨326, by decide⟩
  | ⟨26, _⟩, ⟨25, _⟩ => ⟨319, by decide⟩
  | ⟨26, _⟩, ⟨27, _⟩ => ⟨318, by decide⟩
  | ⟨27, _⟩, ⟨20, _⟩ => ⟨333, by decide⟩
  | ⟨27, _⟩, ⟨26, _⟩ => ⟨334, by decide⟩
  | ⟨27, _⟩, ⟨28, _⟩ => ⟨341, by decide⟩
  | ⟨28, _⟩, ⟨7, _⟩ => ⟨352, by decide⟩
  | ⟨28, _⟩, ⟨27, _⟩ => ⟨349, by decide⟩
  | ⟨28, _⟩, ⟨29, _⟩ => ⟨348, by decide⟩
  | ⟨29, _⟩, ⟨0, _⟩ => ⟨355, by decide⟩
  | ⟨29, _⟩, ⟨12, _⟩ => ⟨363, by decide⟩
  | ⟨29, _⟩, ⟨28, _⟩ => ⟨356, by decide⟩
  | _, _ => ⟨0, by decide⟩

def cornerMin (a b c : Fin 30) : ℕ :=
  match a, b, c with
  | ⟨1, _⟩, ⟨0, _⟩, ⟨17, _⟩ => 3
  | ⟨1, _⟩, ⟨0, _⟩, ⟨29, _⟩ => 5
  | ⟨17, _⟩, ⟨0, _⟩, ⟨1, _⟩ => 3
  | ⟨17, _⟩, ⟨0, _⟩, ⟨29, _⟩ => 3
  | ⟨29, _⟩, ⟨0, _⟩, ⟨1, _⟩ => 5
  | ⟨29, _⟩, ⟨0, _⟩, ⟨17, _⟩ => 3
  | ⟨0, _⟩, ⟨1, _⟩, ⟨2, _⟩ => 2
  | ⟨0, _⟩, ⟨1, _⟩, ⟨22, _⟩ => 3
  | ⟨2, _⟩, ⟨1, _⟩, ⟨0, _⟩ => 2
  | ⟨2, _⟩, ⟨1, _⟩, ⟨22, _⟩ => 2
  | ⟨22, _⟩, ⟨1, _⟩, ⟨0, _⟩ => 3
  | ⟨22, _⟩, ⟨1, _⟩, ⟨2, _⟩ => 2
  | ⟨1, _⟩, ⟨2, _⟩, ⟨3, _⟩ => 3
  | ⟨1, _⟩, ⟨2, _⟩, ⟨9, _⟩ => 5
  | ⟨3, _⟩, ⟨2, _⟩, ⟨1, _⟩ => 3
  | ⟨3, _⟩, ⟨2, _⟩, ⟨9, _⟩ => 3
  | ⟨9, _⟩, ⟨2, _⟩, ⟨1, _⟩ => 5
  | ⟨9, _⟩, ⟨2, _⟩, ⟨3, _⟩ => 3
  | ⟨2, _⟩, ⟨3, _⟩, ⟨4, _⟩ => 5
  | ⟨2, _⟩, ⟨3, _⟩, ⟨26, _⟩ => 3
  | ⟨4, _⟩, ⟨3, _⟩, ⟨2, _⟩ => 5
  | ⟨4, _⟩, ⟨3, _⟩, ⟨26, _⟩ => 3
  | ⟨26, _⟩, ⟨3, _⟩, ⟨2, _⟩ => 3
  | ⟨26, _⟩, ⟨3, _⟩, ⟨4, _⟩ => 3
  | ⟨3, _⟩, ⟨4, _⟩, ⟨5, _⟩ => 2
  | ⟨3, _⟩, ⟨4, _⟩, ⟨13, _⟩ => 3
  | ⟨5, _⟩, ⟨4, _⟩, ⟨3, _⟩ => 2
  | ⟨5, _⟩, ⟨4, _⟩, ⟨13, _⟩ => 2
  | ⟨13, _⟩, ⟨4, _⟩, ⟨3, _⟩ => 3
  | ⟨13, _⟩, ⟨4, _⟩, ⟨5, _⟩ => 2
  | ⟨4, _⟩, ⟨5, _⟩, ⟨6, _⟩ => 3
  | ⟨4, _⟩, ⟨5, _⟩, ⟨18, _⟩ => 5
  | ⟨6, _⟩, ⟨5, _⟩, ⟨4, _⟩ => 3
  | ⟨6, _⟩, ⟨5, _⟩, ⟨18, _⟩ => 3
  | ⟨18, _⟩, ⟨5, _⟩, ⟨4, _⟩ => 5
  | ⟨18, _⟩, ⟨5, _⟩, ⟨6, _⟩ => 3
  | ⟨5, _⟩, ⟨6, _⟩, ⟨7, _⟩ => 5
  | ⟨5, _⟩, ⟨6, _⟩, ⟨23, _⟩ => 3
  | ⟨7, _⟩, ⟨6, _⟩, ⟨5, _⟩ => 5
  | ⟨7, _⟩, ⟨6, _⟩, ⟨23, _⟩ => 3
  | ⟨23, _⟩, ⟨6, _⟩, ⟨5, _⟩ => 3
  | ⟨23, _⟩, ⟨6, _⟩, ⟨7, _⟩ => 3
  | ⟨6, _⟩, ⟨7, _⟩, ⟨8, _⟩ => 2
  | ⟨6, _⟩, ⟨7, _⟩, ⟨28, _⟩ => 3
  | ⟨8, _⟩, ⟨7, _⟩, ⟨6, _⟩ => 2
  | ⟨8, _⟩, ⟨7, _⟩, ⟨28, _⟩ => 2
  | ⟨28, _⟩, ⟨7, _⟩, ⟨6, _⟩ => 3
  | ⟨28, _⟩, ⟨7, _⟩, ⟨8, _⟩ => 2
  | ⟨7, _⟩, ⟨8, _⟩, ⟨9, _⟩ => 3
  | ⟨7, _⟩, ⟨8, _⟩, ⟨15, _⟩ => 5
  | ⟨9, _⟩, ⟨8, _⟩, ⟨7, _⟩ => 3
  | ⟨9, _⟩, ⟨8, _⟩, ⟨15, _⟩ => 3
  | ⟨15, _⟩, ⟨8, _⟩, ⟨7, _⟩ => 5
  | ⟨15, _⟩, ⟨8, _⟩, ⟨9, _⟩ => 3
  | ⟨2, _⟩, ⟨9, _⟩, ⟨8, _⟩ => 3
  | ⟨2, _⟩, ⟨9, _⟩, ⟨10, _⟩ => 3
  | ⟨8, _⟩, ⟨9, _⟩, ⟨2, _⟩ => 3
  | ⟨8, _⟩, ⟨9, _⟩, ⟨10, _⟩ => 5
  | ⟨10, _⟩, ⟨9, _⟩, ⟨2, _⟩ => 3
  | ⟨10, _⟩, ⟨9, _⟩, ⟨8, _⟩ => 5
  | ⟨9, _⟩, ⟨10, _⟩, ⟨11, _⟩ => 2
  | ⟨9, _⟩, ⟨10, _⟩, ⟨19, _⟩ => 3
  | ⟨11, _⟩, ⟨10, _⟩, ⟨9, _⟩ => 2
  | ⟨11, _⟩, ⟨10, _⟩, ⟨19, _⟩ => 2
  | ⟨19, _⟩, ⟨10, _⟩, ⟨9, _⟩ => 3
  | ⟨19, _⟩, ⟨10, _⟩, ⟨11, _⟩ => 2
  | ⟨10, _⟩, ⟨11, _⟩, ⟨12, _⟩ => 3
  | ⟨10, _⟩, ⟨11, _⟩, ⟨24, _⟩ => 5
  | ⟨12, _⟩, ⟨11, _⟩, ⟨10, _⟩ => 3
  | ⟨12, _⟩, ⟨11, _⟩, ⟨24, _⟩ => 3
  | ⟨24, _⟩, ⟨11, _⟩, ⟨10, _⟩ => 5
  | ⟨24, _⟩, ⟨11, _⟩, ⟨12, _⟩ => 3
  | ⟨11, _⟩, ⟨12, _⟩, ⟨13, _⟩ => 5
  | ⟨11, _⟩, ⟨12, _⟩, ⟨29, _⟩ => 3
  | ⟨13, _⟩, ⟨12, _⟩, ⟨11, _⟩ => 5
  | ⟨13, _⟩, ⟨12, _⟩, ⟨29, _⟩ => 3
  | ⟨29, _⟩, ⟨12, _⟩, ⟨11, _⟩ => 3
  | ⟨29, _⟩, ⟨12, _⟩, ⟨13, _⟩ => 3
  | ⟨4, _⟩, ⟨13, _⟩, ⟨12, _⟩ => 3
  | ⟨4, _⟩, ⟨13, _⟩, ⟨14, _⟩ => 2
  | ⟨12, _⟩, ⟨13, _⟩, ⟨4, _⟩ => 3
  | ⟨12, _⟩, ⟨13, _⟩, ⟨14, _⟩ => 2
  | ⟨14, _⟩, ⟨13, _⟩, ⟨4, _⟩ => 2
  | ⟨14, _⟩, ⟨13, _⟩, ⟨12, _⟩ => 2
  | ⟨13, _⟩, ⟨14, _⟩, ⟨15, _⟩ => 3
  | ⟨13, _⟩, ⟨14, _⟩, ⟨21, _⟩ => 5
  | ⟨15, _⟩, ⟨14, _⟩, ⟨13, _⟩ => 3
  | ⟨15, _⟩, ⟨14, _⟩, ⟨21, _⟩ => 3
  | ⟨21, _⟩, ⟨14, _⟩, ⟨13, _⟩ => 5
  | ⟨21, _⟩, ⟨14, _⟩, ⟨15, _⟩ => 3
  | ⟨8, _⟩, ⟨15, _⟩, ⟨14, _⟩ => 3
  | ⟨8, _⟩, ⟨15, _⟩, ⟨16, _⟩ => 3
  | ⟨14, _⟩, ⟨15, _⟩, ⟨8, _⟩ => 3
  | ⟨14, _⟩, ⟨15, _⟩, ⟨16, _⟩ => 5
  | ⟨16, _⟩, ⟨15, _⟩, ⟨8, _⟩ => 3
  | ⟨16, _⟩, ⟨15, _⟩, ⟨14, _⟩ => 5
  | ⟨15, _⟩, ⟨16, _⟩, ⟨17, _⟩ => 2
  | ⟨15, _⟩, ⟨16, _⟩, ⟨25, _⟩ => 3
  | ⟨17, _⟩, ⟨16, _⟩, ⟨15, _⟩ => 2
  | ⟨17, _⟩, ⟨16, _⟩, ⟨25, _⟩ => 2
  | ⟨25, _⟩, ⟨16, _⟩, ⟨15, _⟩ => 3
  | ⟨25, _⟩, ⟨16, _⟩, ⟨17, _⟩ => 2
  | ⟨0, _⟩, ⟨17, _⟩, ⟨16, _⟩ => 5
  | ⟨0, _⟩, ⟨17, _⟩, ⟨18, _⟩ => 3
  | ⟨16, _⟩, ⟨17, _⟩, ⟨0, _⟩ => 5
  | ⟨16, _⟩, ⟨17, _⟩, ⟨18, _⟩ => 3
  | ⟨18, _⟩, ⟨17, _⟩, ⟨0, _⟩ => 3
  | ⟨18, _⟩, ⟨17, _⟩, ⟨16, _⟩ => 3
  | ⟨5, _⟩, ⟨18, _⟩, ⟨17, _⟩ => 3
  | ⟨5, _⟩, ⟨18, _⟩, ⟨19, _⟩ => 3
  | ⟨17, _⟩, ⟨18, _⟩, ⟨5, _⟩ => 3
  | ⟨17, _⟩, ⟨18, _⟩, ⟨19, _⟩ => 5
  | ⟨19, _⟩, ⟨18, _⟩, ⟨5, _⟩ => 3
  | ⟨19, _⟩, ⟨18, _⟩, ⟨17, _⟩ => 5
  | ⟨10, _⟩, ⟨19, _⟩, ⟨18, _⟩ => 3
  | ⟨10, _⟩, ⟨19, _⟩, ⟨20, _⟩ => 2
  | ⟨18, _⟩, ⟨19, _⟩, ⟨10, _⟩ => 3
  | ⟨18, _⟩, ⟨19, _⟩, ⟨20, _⟩ => 2
  | ⟨20, _⟩, ⟨19, _⟩, ⟨10, _⟩ => 2
  | ⟨20, _⟩, ⟨19, _⟩, ⟨18, _⟩ => 2
  | ⟨19, _⟩, ⟨20, _⟩, ⟨21, _⟩ => 3
  | ⟨19, _⟩, ⟨20, _⟩, ⟨27, _⟩ => 5
  | ⟨21, _⟩, ⟨20, _⟩, ⟨19, _⟩ => 3
  | ⟨21, _⟩, ⟨20, _⟩, ⟨27, _⟩ => 3
  | ⟨27, _⟩, ⟨20, _⟩, ⟨19, _⟩ => 5
  | ⟨27, _⟩, ⟨20, _⟩, ⟨21, _⟩ => 3
  | ⟨14, _⟩, ⟨21, _⟩, ⟨20, _⟩ => 3
  | ⟨14, _⟩, ⟨21, _⟩, ⟨22, _⟩ => 3
  | ⟨20, _⟩, ⟨21, _⟩, ⟨14, _⟩ => 3
  | ⟨20, _⟩, ⟨21, _⟩, ⟨22, _⟩ => 5
  | ⟨22, _⟩, ⟨21, _⟩, ⟨14, _⟩ => 3
  | ⟨22, _⟩, ⟨21, _⟩, ⟨20, _⟩ => 5
  | ⟨1, _⟩, ⟨22, _⟩, ⟨21, _⟩ => 3
  | ⟨1, _⟩, ⟨22, _⟩, ⟨23, _⟩ => 2
  | ⟨21, _⟩, ⟨22, _⟩, ⟨1, _⟩ => 3
  | ⟨21, _⟩, ⟨22, _⟩, ⟨23, _⟩ => 2
  | ⟨23, _⟩, ⟨22, _⟩, ⟨1, _⟩ => 2
  | ⟨23, _⟩, ⟨22, _⟩, ⟨21, _⟩ => 2
  | ⟨6, _⟩, ⟨23, _⟩, ⟨22, _⟩ => 5
  | ⟨6, _⟩, ⟨23, _⟩, ⟨24, _⟩ => 3
  | ⟨22, _⟩, ⟨23, _⟩, ⟨6, _⟩ => 5
  | ⟨22, _⟩, ⟨23, _⟩, ⟨24, _⟩ => 3
  | ⟨24, _⟩, ⟨23, _⟩, ⟨6, _⟩ => 3
  | ⟨24, _⟩, ⟨23, _⟩, ⟨22, _⟩ => 3
  | ⟨11, _⟩, ⟨24, _⟩, ⟨23, _⟩ => 3
  | ⟨11, _⟩, ⟨24, _⟩, ⟨25, _⟩ => 3
  | ⟨23, _⟩, ⟨24, _⟩, ⟨11, _⟩ => 3
  | ⟨23, _⟩, ⟨24, _⟩, ⟨25, _⟩ => 5
  | ⟨25, _⟩, ⟨24, _⟩, ⟨11, _⟩ => 3
  | ⟨25, _⟩, ⟨24, _⟩, ⟨23, _⟩ => 5
  | ⟨16, _⟩, ⟨25, _⟩, ⟨24, _⟩ => 3
  | ⟨16, _⟩, ⟨25, _⟩, ⟨26, _⟩ => 2
  | ⟨24, _⟩, ⟨25, _⟩, ⟨16, _⟩ => 3
  | ⟨24, _⟩, ⟨25, _⟩, ⟨26, _⟩ => 2
  | ⟨26, _⟩, ⟨25, _⟩, ⟨16, _⟩ => 2
  | ⟨26, _⟩, ⟨25, _⟩, ⟨24, _⟩ => 2
  | ⟨3, _⟩, ⟨26, _⟩, ⟨25, _⟩ => 5
  | ⟨3, _⟩, ⟨26, _⟩, ⟨27, _⟩ => 3
  | ⟨25, _⟩, ⟨26, _⟩, ⟨3, _⟩ => 5
  | ⟨25, _⟩, ⟨26, _⟩, ⟨27, _⟩ => 3
  | ⟨27, _⟩, ⟨26, _⟩, ⟨3, _⟩ => 3
  | ⟨27, _⟩, ⟨26, _⟩, ⟨25, _⟩ => 3
  | ⟨20, _⟩, ⟨27, _⟩, ⟨26, _⟩ => 3
  | ⟨20, _⟩, ⟨27, _⟩, ⟨28, _⟩ => 3
  | ⟨26, _⟩, ⟨27, _⟩, ⟨20, _⟩ => 3
  | ⟨26, _⟩, ⟨27, _⟩, ⟨28, _⟩ => 5
  | ⟨28, _⟩, ⟨27, _⟩, ⟨20, _⟩ => 3
  | ⟨28, _⟩, ⟨27, _⟩, ⟨26, _⟩ => 5
  | ⟨7, _⟩, ⟨28, _⟩, ⟨27, _⟩ => 3
  | ⟨7, _⟩, ⟨28, _⟩, ⟨29, _⟩ => 2
  | ⟨27, _⟩, ⟨28, _⟩, ⟨7, _⟩ => 3
  | ⟨27, _⟩, ⟨28, _⟩, ⟨29, _⟩ => 2
  | ⟨29, _⟩, ⟨28, _⟩, ⟨7, _⟩ => 2
  | ⟨29, _⟩, ⟨28, _⟩, ⟨27, _⟩ => 2
  | ⟨0, _⟩, ⟨29, _⟩, ⟨12, _⟩ => 3
  | ⟨0, _⟩, ⟨29, _⟩, ⟨28, _⟩ => 3
  | ⟨12, _⟩, ⟨29, _⟩, ⟨0, _⟩ => 3
  | ⟨12, _⟩, ⟨29, _⟩, ⟨28, _⟩ => 5
  | ⟨28, _⟩, ⟨29, _⟩, ⟨0, _⟩ => 3
  | ⟨28, _⟩, ⟨29, _⟩, ⟨12, _⟩ => 5
  | _, _, _ => 0

def cornerPot (a b : Fin 30) (u : Fin 370) : ℕ :=
  match a, b with
  | ⟨1, _⟩, ⟨0, _⟩ => if 0 ≤ u.val ∧ u.val < 15 then (if u.val < 7 then (if u.val < 3 then (if u.val < 1 then 3 else (if u.val < 2 then 5 else 4)) else (if u.val < 5 then (if u.val < 4 then 5 else 5) else (if u.val < 6 then 3 else 4))) else (if u.val < 11 then (if u.val < 9 then (if u.val < 8 then 4 else 0) else (if u.val < 10 then 2 else 1)) else (if u.val < 13 then (if u.val < 12 then 2 else 2) else (if u.val < 14 then 1 else 2)))) else 0
  | ⟨17, _⟩, ⟨0, _⟩ => if 0 ≤ u.val ∧ u.val < 15 then (if u.val < 7 then (if u.val < 3 then (if u.val < 1 then 0 else (if u.val < 2 then 3 else 1)) else (if u.val < 5 then (if u.val < 4 then 2 else 2) else (if u.val < 6 then 4 else 4))) else (if u.val < 11 then (if u.val < 9 then (if u.val < 8 then 3 else 3) else (if u.val < 10 then 1 else 2)) else (if u.val < 13 then (if u.val < 12 then 2 else 4) else (if u.val < 14 then 4 else 3)))) else 0
  | ⟨29, _⟩, ⟨0, _⟩ => if 0 ≤ u.val ∧ u.val < 15 then (if u.val < 7 then (if u.val < 3 then (if u.val < 1 then 3 else (if u.val < 2 then 0 else 2)) else (if u.val < 5 then (if u.val < 4 then 1 else 2) else (if u.val < 6 then 2 else 1))) else (if u.val < 11 then (if u.val < 9 then (if u.val < 8 then 2 else 5) else (if u.val < 10 then 4 else 5)) else (if u.val < 13 then (if u.val < 12 then 5 else 3) else (if u.val < 14 then 4 else 4)))) else 0
  | ⟨0, _⟩, ⟨1, _⟩ => if 15 ≤ u.val ∧ u.val < 22 then (if u.val < 18 then (if u.val < 16 then 2 else (if u.val < 17 then 0 else 1)) else (if u.val < 20 then (if u.val < 19 then 1 else 3) else (if u.val < 21 then 3 else 2))) else 0
  | ⟨2, _⟩, ⟨1, _⟩ => if 15 ≤ u.val ∧ u.val < 22 then (if u.val < 18 then (if u.val < 16 then 0 else (if u.val < 17 then 2 else 1)) else (if u.val < 20 then (if u.val < 19 then 2 else 2) else (if u.val < 21 then 1 else 2))) else 0
  | ⟨22, _⟩, ⟨1, _⟩ => if 15 ≤ u.val ∧ u.val < 22 then (if u.val < 18 then (if u.val < 16 then 2 else (if u.val < 17 then 3 else 3)) else (if u.val < 20 then (if u.val < 19 then 2 else 0) else (if u.val < 21 then 1 else 1))) else 0
  | ⟨1, _⟩, ⟨2, _⟩ => if 22 ≤ u.val ∧ u.val < 37 then (if u.val < 29 then (if u.val < 25 then (if u.val < 23 then 3 else (if u.val < 24 then 0 else 2)) else (if u.val < 27 then (if u.val < 26 then 1 else 2) else (if u.val < 28 then 2 else 1))) else (if u.val < 33 then (if u.val < 31 then (if u.val < 30 then 2 else 5) else (if u.val < 32 then 4 else 5)) else (if u.val < 35 then (if u.val < 34 then 5 else 3) else (if u.val < 36 then 4 else 4)))) else 0
  | ⟨3, _⟩, ⟨2, _⟩ => if 22 ≤ u.val ∧ u.val < 37 then (if u.val < 29 then (if u.val < 25 then (if u.val < 23 then 0 else (if u.val < 24 then 3 else 1)) else (if u.val < 27 then (if u.val < 26 then 2 else 2) else (if u.val < 28 then 4 else 4))) else (if u.val < 33 then (if u.val < 31 then (if u.val < 30 then 3 else 3) else (if u.val < 32 then 1 else 2)) else (if u.val < 35 then (if u.val < 34 then 2 else 4) else (if u.val < 36 then 4 else 3)))) else 0
  | ⟨9, _⟩, ⟨2, _⟩ => if 22 ≤ u.val ∧ u.val < 37 then (if u.val < 29 then (if u.val < 25 then (if u.val < 23 then 3 else (if u.val < 24 then 5 else 4)) else (if u.val < 27 then (if u.val < 26 then 5 else 5) else (if u.val < 28 then 3 else 4))) else (if u.val < 33 then (if u.val < 31 then (if u.val < 30 then 4 else 0) else (if u.val < 32 then 2 else 1)) else (if u.val < 35 then (if u.val < 34 then 2 else 2) else (if u.val < 36 then 1 else 2)))) else 0
  | ⟨2, _⟩, ⟨3, _⟩ => if 37 ≤ u.val ∧ u.val < 52 then (if u.val < 44 then (if u.val < 40 then (if u.val < 38 then 3 else (if u.val < 39 then 0 else 2)) else (if u.val < 42 then (if u.val < 41 then 1 else 2) else (if u.val < 43 then 2 else 1))) else (if u.val < 48 then (if u.val < 46 then (if u.val < 45 then 2 else 5) else (if u.val < 47 then 4 else 5)) else (if u.val < 50 then (if u.val < 49 then 5 else 3) else (if u.val < 51 then 4 else 4)))) else 0
  | ⟨4, _⟩, ⟨3, _⟩ => if 37 ≤ u.val ∧ u.val < 52 then (if u.val < 44 then (if u.val < 40 then (if u.val < 38 then 3 else (if u.val < 39 then 5 else 4)) else (if u.val < 42 then (if u.val < 41 then 5 else 5) else (if u.val < 43 then 3 else 4))) else (if u.val < 48 then (if u.val < 46 then (if u.val < 45 then 4 else 0) else (if u.val < 47 then 2 else 1)) else (if u.val < 50 then (if u.val < 49 then 2 else 2) else (if u.val < 51 then 1 else 2)))) else 0
  | ⟨26, _⟩, ⟨3, _⟩ => if 37 ≤ u.val ∧ u.val < 52 then (if u.val < 44 then (if u.val < 40 then (if u.val < 38 then 0 else (if u.val < 39 then 3 else 1)) else (if u.val < 42 then (if u.val < 41 then 2 else 2) else (if u.val < 43 then 4 else 4))) else (if u.val < 48 then (if u.val < 46 then (if u.val < 45 then 3 else 3) else (if u.val < 47 then 1 else 2)) else (if u.val < 50 then (if u.val < 49 then 2 else 4) else (if u.val < 51 then 4 else 3)))) else 0
  | ⟨3, _⟩, ⟨4, _⟩ => if 52 ≤ u.val ∧ u.val < 59 then (if u.val < 55 then (if u.val < 53 then 2 else (if u.val < 54 then 0 else 1)) else (if u.val < 57 then (if u.val < 56 then 1 else 3) else (if u.val < 58 then 3 else 2))) else 0
  | ⟨5, _⟩, ⟨4, _⟩ => if 52 ≤ u.val ∧ u.val < 59 then (if u.val < 55 then (if u.val < 53 then 0 else (if u.val < 54 then 2 else 1)) else (if u.val < 57 then (if u.val < 56 then 2 else 2) else (if u.val < 58 then 1 else 2))) else 0
  | ⟨13, _⟩, ⟨4, _⟩ => if 52 ≤ u.val ∧ u.val < 59 then (if u.val < 55 then (if u.val < 53 then 2 else (if u.val < 54 then 3 else 3)) else (if u.val < 57 then (if u.val < 56 then 2 else 0) else (if u.val < 58 then 1 else 1))) else 0
  | ⟨4, _⟩, ⟨5, _⟩ => if 59 ≤ u.val ∧ u.val < 74 then (if u.val < 66 then (if u.val < 62 then (if u.val < 60 then 3 else (if u.val < 61 then 0 else 2)) else (if u.val < 64 then (if u.val < 63 then 1 else 2) else (if u.val < 65 then 2 else 1))) else (if u.val < 70 then (if u.val < 68 then (if u.val < 67 then 2 else 5) else (if u.val < 69 then 4 else 5)) else (if u.val < 72 then (if u.val < 71 then 5 else 3) else (if u.val < 73 then 4 else 4)))) else 0
  | ⟨6, _⟩, ⟨5, _⟩ => if 59 ≤ u.val ∧ u.val < 74 then (if u.val < 66 then (if u.val < 62 then (if u.val < 60 then 0 else (if u.val < 61 then 3 else 1)) else (if u.val < 64 then (if u.val < 63 then 2 else 2) else (if u.val < 65 then 4 else 4))) else (if u.val < 70 then (if u.val < 68 then (if u.val < 67 then 3 else 3) else (if u.val < 69 then 1 else 2)) else (if u.val < 72 then (if u.val < 71 then 2 else 4) else (if u.val < 73 then 4 else 3)))) else 0
  | ⟨18, _⟩, ⟨5, _⟩ => if 59 ≤ u.val ∧ u.val < 74 then (if u.val < 66 then (if u.val < 62 then (if u.val < 60 then 3 else (if u.val < 61 then 5 else 4)) else (if u.val < 64 then (if u.val < 63 then 5 else 5) else (if u.val < 65 then 3 else 4))) else (if u.val < 70 then (if u.val < 68 then (if u.val < 67 then 4 else 0) else (if u.val < 69 then 2 else 1)) else (if u.val < 72 then (if u.val < 71 then 2 else 2) else (if u.val < 73 then 1 else 2)))) else 0
  | ⟨5, _⟩, ⟨6, _⟩ => if 74 ≤ u.val ∧ u.val < 89 then (if u.val < 81 then (if u.val < 77 then (if u.val < 75 then 3 else (if u.val < 76 then 0 else 2)) else (if u.val < 79 then (if u.val < 78 then 1 else 2) else (if u.val < 80 then 2 else 1))) else (if u.val < 85 then (if u.val < 83 then (if u.val < 82 then 2 else 5) else (if u.val < 84 then 4 else 5)) else (if u.val < 87 then (if u.val < 86 then 5 else 3) else (if u.val < 88 then 4 else 4)))) else 0
  | ⟨7, _⟩, ⟨6, _⟩ => if 74 ≤ u.val ∧ u.val < 89 then (if u.val < 81 then (if u.val < 77 then (if u.val < 75 then 3 else (if u.val < 76 then 5 else 4)) else (if u.val < 79 then (if u.val < 78 then 5 else 5) else (if u.val < 80 then 3 else 4))) else (if u.val < 85 then (if u.val < 83 then (if u.val < 82 then 4 else 0) else (if u.val < 84 then 2 else 1)) else (if u.val < 87 then (if u.val < 86 then 2 else 2) else (if u.val < 88 then 1 else 2)))) else 0
  | ⟨23, _⟩, ⟨6, _⟩ => if 74 ≤ u.val ∧ u.val < 89 then (if u.val < 81 then (if u.val < 77 then (if u.val < 75 then 0 else (if u.val < 76 then 3 else 1)) else (if u.val < 79 then (if u.val < 78 then 2 else 2) else (if u.val < 80 then 4 else 4))) else (if u.val < 85 then (if u.val < 83 then (if u.val < 82 then 3 else 3) else (if u.val < 84 then 1 else 2)) else (if u.val < 87 then (if u.val < 86 then 2 else 4) else (if u.val < 88 then 4 else 3)))) else 0
  | ⟨6, _⟩, ⟨7, _⟩ => if 89 ≤ u.val ∧ u.val < 96 then (if u.val < 92 then (if u.val < 90 then 2 else (if u.val < 91 then 0 else 1)) else (if u.val < 94 then (if u.val < 93 then 1 else 3) else (if u.val < 95 then 3 else 2))) else 0
  | ⟨8, _⟩, ⟨7, _⟩ => if 89 ≤ u.val ∧ u.val < 96 then (if u.val < 92 then (if u.val < 90 then 0 else (if u.val < 91 then 2 else 1)) else (if u.val < 94 then (if u.val < 93 then 2 else 2) else (if u.val < 95 then 1 else 2))) else 0
  | ⟨28, _⟩, ⟨7, _⟩ => if 89 ≤ u.val ∧ u.val < 96 then (if u.val < 92 then (if u.val < 90 then 2 else (if u.val < 91 then 3 else 3)) else (if u.val < 94 then (if u.val < 93 then 2 else 0) else (if u.val < 95 then 1 else 1))) else 0
  | ⟨7, _⟩, ⟨8, _⟩ => if 96 ≤ u.val ∧ u.val < 111 then (if u.val < 103 then (if u.val < 99 then (if u.val < 97 then 3 else (if u.val < 98 then 0 else 2)) else (if u.val < 101 then (if u.val < 100 then 1 else 2) else (if u.val < 102 then 2 else 1))) else (if u.val < 107 then (if u.val < 105 then (if u.val < 104 then 2 else 5) else (if u.val < 106 then 4 else 5)) else (if u.val < 109 then (if u.val < 108 then 5 else 3) else (if u.val < 110 then 4 else 4)))) else 0
  | ⟨9, _⟩, ⟨8, _⟩ => if 96 ≤ u.val ∧ u.val < 111 then (if u.val < 103 then (if u.val < 99 then (if u.val < 97 then 0 else (if u.val < 98 then 3 else 1)) else (if u.val < 101 then (if u.val < 100 then 2 else 2) else (if u.val < 102 then 4 else 4))) else (if u.val < 107 then (if u.val < 105 then (if u.val < 104 then 3 else 3) else (if u.val < 106 then 1 else 2)) else (if u.val < 109 then (if u.val < 108 then 2 else 4) else (if u.val < 110 then 4 else 3)))) else 0
  | ⟨15, _⟩, ⟨8, _⟩ => if 96 ≤ u.val ∧ u.val < 111 then (if u.val < 103 then (if u.val < 99 then (if u.val < 97 then 3 else (if u.val < 98 then 5 else 4)) else (if u.val < 101 then (if u.val < 100 then 5 else 5) else (if u.val < 102 then 3 else 4))) else (if u.val < 107 then (if u.val < 105 then (if u.val < 104 then 4 else 0) else (if u.val < 106 then 2 else 1)) else (if u.val < 109 then (if u.val < 108 then 2 else 2) else (if u.val < 110 then 1 else 2)))) else 0
  | ⟨2, _⟩, ⟨9, _⟩ => if 111 ≤ u.val ∧ u.val < 126 then (if u.val < 118 then (if u.val < 114 then (if u.val < 112 then 0 else (if u.val < 113 then 3 else 1)) else (if u.val < 116 then (if u.val < 115 then 2 else 2) else (if u.val < 117 then 4 else 4))) else (if u.val < 122 then (if u.val < 120 then (if u.val < 119 then 3 else 3) else (if u.val < 121 then 1 else 2)) else (if u.val < 124 then (if u.val < 123 then 2 else 4) else (if u.val < 125 then 4 else 3)))) else 0
  | ⟨8, _⟩, ⟨9, _⟩ => if 111 ≤ u.val ∧ u.val < 126 then (if u.val < 118 then (if u.val < 114 then (if u.val < 112 then 3 else (if u.val < 113 then 0 else 2)) else (if u.val < 116 then (if u.val < 115 then 1 else 2) else (if u.val < 117 then 2 else 1))) else (if u.val < 122 then (if u.val < 120 then (if u.val < 119 then 2 else 5) else (if u.val < 121 then 4 else 5)) else (if u.val < 124 then (if u.val < 123 then 5 else 3) else (if u.val < 125 then 4 else 4)))) else 0
  | ⟨10, _⟩, ⟨9, _⟩ => if 111 ≤ u.val ∧ u.val < 126 then (if u.val < 118 then (if u.val < 114 then (if u.val < 112 then 3 else (if u.val < 113 then 5 else 4)) else (if u.val < 116 then (if u.val < 115 then 5 else 5) else (if u.val < 117 then 3 else 4))) else (if u.val < 122 then (if u.val < 120 then (if u.val < 119 then 4 else 0) else (if u.val < 121 then 2 else 1)) else (if u.val < 124 then (if u.val < 123 then 2 else 2) else (if u.val < 125 then 1 else 2)))) else 0
  | ⟨9, _⟩, ⟨10, _⟩ => if 126 ≤ u.val ∧ u.val < 133 then (if u.val < 129 then (if u.val < 127 then 2 else (if u.val < 128 then 0 else 1)) else (if u.val < 131 then (if u.val < 130 then 1 else 3) else (if u.val < 132 then 3 else 2))) else 0
  | ⟨11, _⟩, ⟨10, _⟩ => if 126 ≤ u.val ∧ u.val < 133 then (if u.val < 129 then (if u.val < 127 then 0 else (if u.val < 128 then 2 else 1)) else (if u.val < 131 then (if u.val < 130 then 2 else 2) else (if u.val < 132 then 1 else 2))) else 0
  | ⟨19, _⟩, ⟨10, _⟩ => if 126 ≤ u.val ∧ u.val < 133 then (if u.val < 129 then (if u.val < 127 then 2 else (if u.val < 128 then 3 else 3)) else (if u.val < 131 then (if u.val < 130 then 2 else 0) else (if u.val < 132 then 1 else 1))) else 0
  | ⟨10, _⟩, ⟨11, _⟩ => if 133 ≤ u.val ∧ u.val < 148 then (if u.val < 140 then (if u.val < 136 then (if u.val < 134 then 3 else (if u.val < 135 then 0 else 2)) else (if u.val < 138 then (if u.val < 137 then 1 else 2) else (if u.val < 139 then 2 else 1))) else (if u.val < 144 then (if u.val < 142 then (if u.val < 141 then 2 else 5) else (if u.val < 143 then 4 else 5)) else (if u.val < 146 then (if u.val < 145 then 5 else 3) else (if u.val < 147 then 4 else 4)))) else 0
  | ⟨12, _⟩, ⟨11, _⟩ => if 133 ≤ u.val ∧ u.val < 148 then (if u.val < 140 then (if u.val < 136 then (if u.val < 134 then 0 else (if u.val < 135 then 3 else 1)) else (if u.val < 138 then (if u.val < 137 then 2 else 2) else (if u.val < 139 then 4 else 4))) else (if u.val < 144 then (if u.val < 142 then (if u.val < 141 then 3 else 3) else (if u.val < 143 then 1 else 2)) else (if u.val < 146 then (if u.val < 145 then 2 else 4) else (if u.val < 147 then 4 else 3)))) else 0
  | ⟨24, _⟩, ⟨11, _⟩ => if 133 ≤ u.val ∧ u.val < 148 then (if u.val < 140 then (if u.val < 136 then (if u.val < 134 then 3 else (if u.val < 135 then 5 else 4)) else (if u.val < 138 then (if u.val < 137 then 5 else 5) else (if u.val < 139 then 3 else 4))) else (if u.val < 144 then (if u.val < 142 then (if u.val < 141 then 4 else 0) else (if u.val < 143 then 2 else 1)) else (if u.val < 146 then (if u.val < 145 then 2 else 2) else (if u.val < 147 then 1 else 2)))) else 0
  | ⟨11, _⟩, ⟨12, _⟩ => if 148 ≤ u.val ∧ u.val < 163 then (if u.val < 155 then (if u.val < 151 then (if u.val < 149 then 3 else (if u.val < 150 then 0 else 2)) else (if u.val < 153 then (if u.val < 152 then 1 else 2) else (if u.val < 154 then 2 else 1))) else (if u.val < 159 then (if u.val < 157 then (if u.val < 156 then 2 else 5) else (if u.val < 158 then 4 else 5)) else (if u.val < 161 then (if u.val < 160 then 5 else 3) else (if u.val < 162 then 4 else 4)))) else 0
  | ⟨13, _⟩, ⟨12, _⟩ => if 148 ≤ u.val ∧ u.val < 163 then (if u.val < 155 then (if u.val < 151 then (if u.val < 149 then 3 else (if u.val < 150 then 5 else 4)) else (if u.val < 153 then (if u.val < 152 then 5 else 5) else (if u.val < 154 then 3 else 4))) else (if u.val < 159 then (if u.val < 157 then (if u.val < 156 then 4 else 0) else (if u.val < 158 then 2 else 1)) else (if u.val < 161 then (if u.val < 160 then 2 else 2) else (if u.val < 162 then 1 else 2)))) else 0
  | ⟨29, _⟩, ⟨12, _⟩ => if 148 ≤ u.val ∧ u.val < 163 then (if u.val < 155 then (if u.val < 151 then (if u.val < 149 then 0 else (if u.val < 150 then 3 else 1)) else (if u.val < 153 then (if u.val < 152 then 2 else 2) else (if u.val < 154 then 4 else 4))) else (if u.val < 159 then (if u.val < 157 then (if u.val < 156 then 3 else 3) else (if u.val < 158 then 1 else 2)) else (if u.val < 161 then (if u.val < 160 then 2 else 4) else (if u.val < 162 then 4 else 3)))) else 0
  | ⟨4, _⟩, ⟨13, _⟩ => if 163 ≤ u.val ∧ u.val < 170 then (if u.val < 166 then (if u.val < 164 then 2 else (if u.val < 165 then 3 else 3)) else (if u.val < 168 then (if u.val < 167 then 2 else 0) else (if u.val < 169 then 1 else 1))) else 0
  | ⟨12, _⟩, ⟨13, _⟩ => if 163 ≤ u.val ∧ u.val < 170 then (if u.val < 166 then (if u.val < 164 then 2 else (if u.val < 165 then 0 else 1)) else (if u.val < 168 then (if u.val < 167 then 1 else 3) else (if u.val < 169 then 3 else 2))) else 0
  | ⟨14, _⟩, ⟨13, _⟩ => if 163 ≤ u.val ∧ u.val < 170 then (if u.val < 166 then (if u.val < 164 then 0 else (if u.val < 165 then 2 else 1)) else (if u.val < 168 then (if u.val < 167 then 2 else 2) else (if u.val < 169 then 1 else 2))) else 0
  | ⟨13, _⟩, ⟨14, _⟩ => if 170 ≤ u.val ∧ u.val < 185 then (if u.val < 177 then (if u.val < 173 then (if u.val < 171 then 3 else (if u.val < 172 then 0 else 2)) else (if u.val < 175 then (if u.val < 174 then 1 else 2) else (if u.val < 176 then 2 else 1))) else (if u.val < 181 then (if u.val < 179 then (if u.val < 178 then 2 else 5) else (if u.val < 180 then 4 else 5)) else (if u.val < 183 then (if u.val < 182 then 5 else 3) else (if u.val < 184 then 4 else 4)))) else 0
  | ⟨15, _⟩, ⟨14, _⟩ => if 170 ≤ u.val ∧ u.val < 185 then (if u.val < 177 then (if u.val < 173 then (if u.val < 171 then 0 else (if u.val < 172 then 3 else 1)) else (if u.val < 175 then (if u.val < 174 then 2 else 2) else (if u.val < 176 then 4 else 4))) else (if u.val < 181 then (if u.val < 179 then (if u.val < 178 then 3 else 3) else (if u.val < 180 then 1 else 2)) else (if u.val < 183 then (if u.val < 182 then 2 else 4) else (if u.val < 184 then 4 else 3)))) else 0
  | ⟨21, _⟩, ⟨14, _⟩ => if 170 ≤ u.val ∧ u.val < 185 then (if u.val < 177 then (if u.val < 173 then (if u.val < 171 then 3 else (if u.val < 172 then 5 else 4)) else (if u.val < 175 then (if u.val < 174 then 5 else 5) else (if u.val < 176 then 3 else 4))) else (if u.val < 181 then (if u.val < 179 then (if u.val < 178 then 4 else 0) else (if u.val < 180 then 2 else 1)) else (if u.val < 183 then (if u.val < 182 then 2 else 2) else (if u.val < 184 then 1 else 2)))) else 0
  | ⟨8, _⟩, ⟨15, _⟩ => if 185 ≤ u.val ∧ u.val < 200 then (if u.val < 192 then (if u.val < 188 then (if u.val < 186 then 0 else (if u.val < 187 then 3 else 1)) else (if u.val < 190 then (if u.val < 189 then 2 else 2) else (if u.val < 191 then 4 else 4))) else (if u.val < 196 then (if u.val < 194 then (if u.val < 193 then 3 else 3) else (if u.val < 195 then 1 else 2)) else (if u.val < 198 then (if u.val < 197 then 2 else 4) else (if u.val < 199 then 4 else 3)))) else 0
  | ⟨14, _⟩, ⟨15, _⟩ => if 185 ≤ u.val ∧ u.val < 200 then (if u.val < 192 then (if u.val < 188 then (if u.val < 186 then 3 else (if u.val < 187 then 0 else 2)) else (if u.val < 190 then (if u.val < 189 then 1 else 2) else (if u.val < 191 then 2 else 1))) else (if u.val < 196 then (if u.val < 194 then (if u.val < 193 then 2 else 5) else (if u.val < 195 then 4 else 5)) else (if u.val < 198 then (if u.val < 197 then 5 else 3) else (if u.val < 199 then 4 else 4)))) else 0
  | ⟨16, _⟩, ⟨15, _⟩ => if 185 ≤ u.val ∧ u.val < 200 then (if u.val < 192 then (if u.val < 188 then (if u.val < 186 then 3 else (if u.val < 187 then 5 else 4)) else (if u.val < 190 then (if u.val < 189 then 5 else 5) else (if u.val < 191 then 3 else 4))) else (if u.val < 196 then (if u.val < 194 then (if u.val < 193 then 4 else 0) else (if u.val < 195 then 2 else 1)) else (if u.val < 198 then (if u.val < 197 then 2 else 2) else (if u.val < 199 then 1 else 2)))) else 0
  | ⟨15, _⟩, ⟨16, _⟩ => if 200 ≤ u.val ∧ u.val < 207 then (if u.val < 203 then (if u.val < 201 then 2 else (if u.val < 202 then 0 else 1)) else (if u.val < 205 then (if u.val < 204 then 1 else 3) else (if u.val < 206 then 3 else 2))) else 0
  | ⟨17, _⟩, ⟨16, _⟩ => if 200 ≤ u.val ∧ u.val < 207 then (if u.val < 203 then (if u.val < 201 then 0 else (if u.val < 202 then 2 else 1)) else (if u.val < 205 then (if u.val < 204 then 2 else 2) else (if u.val < 206 then 1 else 2))) else 0
  | ⟨25, _⟩, ⟨16, _⟩ => if 200 ≤ u.val ∧ u.val < 207 then (if u.val < 203 then (if u.val < 201 then 2 else (if u.val < 202 then 3 else 3)) else (if u.val < 205 then (if u.val < 204 then 2 else 0) else (if u.val < 206 then 1 else 1))) else 0
  | ⟨0, _⟩, ⟨17, _⟩ => if 207 ≤ u.val ∧ u.val < 222 then (if u.val < 214 then (if u.val < 210 then (if u.val < 208 then 3 else (if u.val < 209 then 5 else 4)) else (if u.val < 212 then (if u.val < 211 then 5 else 5) else (if u.val < 213 then 3 else 4))) else (if u.val < 218 then (if u.val < 216 then (if u.val < 215 then 4 else 0) else (if u.val < 217 then 2 else 1)) else (if u.val < 220 then (if u.val < 219 then 2 else 2) else (if u.val < 221 then 1 else 2)))) else 0
  | ⟨16, _⟩, ⟨17, _⟩ => if 207 ≤ u.val ∧ u.val < 222 then (if u.val < 214 then (if u.val < 210 then (if u.val < 208 then 3 else (if u.val < 209 then 0 else 2)) else (if u.val < 212 then (if u.val < 211 then 1 else 2) else (if u.val < 213 then 2 else 1))) else (if u.val < 218 then (if u.val < 216 then (if u.val < 215 then 2 else 5) else (if u.val < 217 then 4 else 5)) else (if u.val < 220 then (if u.val < 219 then 5 else 3) else (if u.val < 221 then 4 else 4)))) else 0
  | ⟨18, _⟩, ⟨17, _⟩ => if 207 ≤ u.val ∧ u.val < 222 then (if u.val < 214 then (if u.val < 210 then (if u.val < 208 then 0 else (if u.val < 209 then 3 else 1)) else (if u.val < 212 then (if u.val < 211 then 2 else 2) else (if u.val < 213 then 4 else 4))) else (if u.val < 218 then (if u.val < 216 then (if u.val < 215 then 3 else 3) else (if u.val < 217 then 1 else 2)) else (if u.val < 220 then (if u.val < 219 then 2 else 4) else (if u.val < 221 then 4 else 3)))) else 0
  | ⟨5, _⟩, ⟨18, _⟩ => if 222 ≤ u.val ∧ u.val < 237 then (if u.val < 229 then (if u.val < 225 then (if u.val < 223 then 0 else (if u.val < 224 then 3 else 1)) else (if u.val < 227 then (if u.val < 226 then 2 else 2) else (if u.val < 228 then 4 else 4))) else (if u.val < 233 then (if u.val < 231 then (if u.val < 230 then 3 else 3) else (if u.val < 232 then 1 else 2)) else (if u.val < 235 then (if u.val < 234 then 2 else 4) else (if u.val < 236 then 4 else 3)))) else 0
  | ⟨17, _⟩, ⟨18, _⟩ => if 222 ≤ u.val ∧ u.val < 237 then (if u.val < 229 then (if u.val < 225 then (if u.val < 223 then 3 else (if u.val < 224 then 0 else 2)) else (if u.val < 227 then (if u.val < 226 then 1 else 2) else (if u.val < 228 then 2 else 1))) else (if u.val < 233 then (if u.val < 231 then (if u.val < 230 then 2 else 5) else (if u.val < 232 then 4 else 5)) else (if u.val < 235 then (if u.val < 234 then 5 else 3) else (if u.val < 236 then 4 else 4)))) else 0
  | ⟨19, _⟩, ⟨18, _⟩ => if 222 ≤ u.val ∧ u.val < 237 then (if u.val < 229 then (if u.val < 225 then (if u.val < 223 then 3 else (if u.val < 224 then 5 else 4)) else (if u.val < 227 then (if u.val < 226 then 5 else 5) else (if u.val < 228 then 3 else 4))) else (if u.val < 233 then (if u.val < 231 then (if u.val < 230 then 4 else 0) else (if u.val < 232 then 2 else 1)) else (if u.val < 235 then (if u.val < 234 then 2 else 2) else (if u.val < 236 then 1 else 2)))) else 0
  | ⟨10, _⟩, ⟨19, _⟩ => if 237 ≤ u.val ∧ u.val < 244 then (if u.val < 240 then (if u.val < 238 then 2 else (if u.val < 239 then 3 else 3)) else (if u.val < 242 then (if u.val < 241 then 2 else 0) else (if u.val < 243 then 1 else 1))) else 0
  | ⟨18, _⟩, ⟨19, _⟩ => if 237 ≤ u.val ∧ u.val < 244 then (if u.val < 240 then (if u.val < 238 then 2 else (if u.val < 239 then 0 else 1)) else (if u.val < 242 then (if u.val < 241 then 1 else 3) else (if u.val < 243 then 3 else 2))) else 0
  | ⟨20, _⟩, ⟨19, _⟩ => if 237 ≤ u.val ∧ u.val < 244 then (if u.val < 240 then (if u.val < 238 then 0 else (if u.val < 239 then 2 else 1)) else (if u.val < 242 then (if u.val < 241 then 2 else 2) else (if u.val < 243 then 1 else 2))) else 0
  | ⟨19, _⟩, ⟨20, _⟩ => if 244 ≤ u.val ∧ u.val < 259 then (if u.val < 251 then (if u.val < 247 then (if u.val < 245 then 3 else (if u.val < 246 then 0 else 2)) else (if u.val < 249 then (if u.val < 248 then 1 else 2) else (if u.val < 250 then 2 else 1))) else (if u.val < 255 then (if u.val < 253 then (if u.val < 252 then 2 else 5) else (if u.val < 254 then 4 else 5)) else (if u.val < 257 then (if u.val < 256 then 5 else 3) else (if u.val < 258 then 4 else 4)))) else 0
  | ⟨21, _⟩, ⟨20, _⟩ => if 244 ≤ u.val ∧ u.val < 259 then (if u.val < 251 then (if u.val < 247 then (if u.val < 245 then 0 else (if u.val < 246 then 3 else 1)) else (if u.val < 249 then (if u.val < 248 then 2 else 2) else (if u.val < 250 then 4 else 4))) else (if u.val < 255 then (if u.val < 253 then (if u.val < 252 then 3 else 3) else (if u.val < 254 then 1 else 2)) else (if u.val < 257 then (if u.val < 256 then 2 else 4) else (if u.val < 258 then 4 else 3)))) else 0
  | ⟨27, _⟩, ⟨20, _⟩ => if 244 ≤ u.val ∧ u.val < 259 then (if u.val < 251 then (if u.val < 247 then (if u.val < 245 then 3 else (if u.val < 246 then 5 else 4)) else (if u.val < 249 then (if u.val < 248 then 5 else 5) else (if u.val < 250 then 3 else 4))) else (if u.val < 255 then (if u.val < 253 then (if u.val < 252 then 4 else 0) else (if u.val < 254 then 2 else 1)) else (if u.val < 257 then (if u.val < 256 then 2 else 2) else (if u.val < 258 then 1 else 2)))) else 0
  | ⟨14, _⟩, ⟨21, _⟩ => if 259 ≤ u.val ∧ u.val < 274 then (if u.val < 266 then (if u.val < 262 then (if u.val < 260 then 0 else (if u.val < 261 then 3 else 1)) else (if u.val < 264 then (if u.val < 263 then 2 else 2) else (if u.val < 265 then 4 else 4))) else (if u.val < 270 then (if u.val < 268 then (if u.val < 267 then 3 else 3) else (if u.val < 269 then 1 else 2)) else (if u.val < 272 then (if u.val < 271 then 2 else 4) else (if u.val < 273 then 4 else 3)))) else 0
  | ⟨20, _⟩, ⟨21, _⟩ => if 259 ≤ u.val ∧ u.val < 274 then (if u.val < 266 then (if u.val < 262 then (if u.val < 260 then 3 else (if u.val < 261 then 0 else 2)) else (if u.val < 264 then (if u.val < 263 then 1 else 2) else (if u.val < 265 then 2 else 1))) else (if u.val < 270 then (if u.val < 268 then (if u.val < 267 then 2 else 5) else (if u.val < 269 then 4 else 5)) else (if u.val < 272 then (if u.val < 271 then 5 else 3) else (if u.val < 273 then 4 else 4)))) else 0
  | ⟨22, _⟩, ⟨21, _⟩ => if 259 ≤ u.val ∧ u.val < 274 then (if u.val < 266 then (if u.val < 262 then (if u.val < 260 then 3 else (if u.val < 261 then 5 else 4)) else (if u.val < 264 then (if u.val < 263 then 5 else 5) else (if u.val < 265 then 3 else 4))) else (if u.val < 270 then (if u.val < 268 then (if u.val < 267 then 4 else 0) else (if u.val < 269 then 2 else 1)) else (if u.val < 272 then (if u.val < 271 then 2 else 2) else (if u.val < 273 then 1 else 2)))) else 0
  | ⟨1, _⟩, ⟨22, _⟩ => if 274 ≤ u.val ∧ u.val < 281 then (if u.val < 277 then (if u.val < 275 then 2 else (if u.val < 276 then 3 else 3)) else (if u.val < 279 then (if u.val < 278 then 2 else 0) else (if u.val < 280 then 1 else 1))) else 0
  | ⟨21, _⟩, ⟨22, _⟩ => if 274 ≤ u.val ∧ u.val < 281 then (if u.val < 277 then (if u.val < 275 then 2 else (if u.val < 276 then 0 else 1)) else (if u.val < 279 then (if u.val < 278 then 1 else 3) else (if u.val < 280 then 3 else 2))) else 0
  | ⟨23, _⟩, ⟨22, _⟩ => if 274 ≤ u.val ∧ u.val < 281 then (if u.val < 277 then (if u.val < 275 then 0 else (if u.val < 276 then 2 else 1)) else (if u.val < 279 then (if u.val < 278 then 2 else 2) else (if u.val < 280 then 1 else 2))) else 0
  | ⟨6, _⟩, ⟨23, _⟩ => if 281 ≤ u.val ∧ u.val < 296 then (if u.val < 288 then (if u.val < 284 then (if u.val < 282 then 3 else (if u.val < 283 then 5 else 4)) else (if u.val < 286 then (if u.val < 285 then 5 else 5) else (if u.val < 287 then 3 else 4))) else (if u.val < 292 then (if u.val < 290 then (if u.val < 289 then 4 else 0) else (if u.val < 291 then 2 else 1)) else (if u.val < 294 then (if u.val < 293 then 2 else 2) else (if u.val < 295 then 1 else 2)))) else 0
  | ⟨22, _⟩, ⟨23, _⟩ => if 281 ≤ u.val ∧ u.val < 296 then (if u.val < 288 then (if u.val < 284 then (if u.val < 282 then 3 else (if u.val < 283 then 0 else 2)) else (if u.val < 286 then (if u.val < 285 then 1 else 2) else (if u.val < 287 then 2 else 1))) else (if u.val < 292 then (if u.val < 290 then (if u.val < 289 then 2 else 5) else (if u.val < 291 then 4 else 5)) else (if u.val < 294 then (if u.val < 293 then 5 else 3) else (if u.val < 295 then 4 else 4)))) else 0
  | ⟨24, _⟩, ⟨23, _⟩ => if 281 ≤ u.val ∧ u.val < 296 then (if u.val < 288 then (if u.val < 284 then (if u.val < 282 then 0 else (if u.val < 283 then 3 else 1)) else (if u.val < 286 then (if u.val < 285 then 2 else 2) else (if u.val < 287 then 4 else 4))) else (if u.val < 292 then (if u.val < 290 then (if u.val < 289 then 3 else 3) else (if u.val < 291 then 1 else 2)) else (if u.val < 294 then (if u.val < 293 then 2 else 4) else (if u.val < 295 then 4 else 3)))) else 0
  | ⟨11, _⟩, ⟨24, _⟩ => if 296 ≤ u.val ∧ u.val < 311 then (if u.val < 303 then (if u.val < 299 then (if u.val < 297 then 0 else (if u.val < 298 then 3 else 1)) else (if u.val < 301 then (if u.val < 300 then 2 else 2) else (if u.val < 302 then 4 else 4))) else (if u.val < 307 then (if u.val < 305 then (if u.val < 304 then 3 else 3) else (if u.val < 306 then 1 else 2)) else (if u.val < 309 then (if u.val < 308 then 2 else 4) else (if u.val < 310 then 4 else 3)))) else 0
  | ⟨23, _⟩, ⟨24, _⟩ => if 296 ≤ u.val ∧ u.val < 311 then (if u.val < 303 then (if u.val < 299 then (if u.val < 297 then 3 else (if u.val < 298 then 0 else 2)) else (if u.val < 301 then (if u.val < 300 then 1 else 2) else (if u.val < 302 then 2 else 1))) else (if u.val < 307 then (if u.val < 305 then (if u.val < 304 then 2 else 5) else (if u.val < 306 then 4 else 5)) else (if u.val < 309 then (if u.val < 308 then 5 else 3) else (if u.val < 310 then 4 else 4)))) else 0
  | ⟨25, _⟩, ⟨24, _⟩ => if 296 ≤ u.val ∧ u.val < 311 then (if u.val < 303 then (if u.val < 299 then (if u.val < 297 then 3 else (if u.val < 298 then 5 else 4)) else (if u.val < 301 then (if u.val < 300 then 5 else 5) else (if u.val < 302 then 3 else 4))) else (if u.val < 307 then (if u.val < 305 then (if u.val < 304 then 4 else 0) else (if u.val < 306 then 2 else 1)) else (if u.val < 309 then (if u.val < 308 then 2 else 2) else (if u.val < 310 then 1 else 2)))) else 0
  | ⟨16, _⟩, ⟨25, _⟩ => if 311 ≤ u.val ∧ u.val < 318 then (if u.val < 314 then (if u.val < 312 then 2 else (if u.val < 313 then 3 else 3)) else (if u.val < 316 then (if u.val < 315 then 2 else 0) else (if u.val < 317 then 1 else 1))) else 0
  | ⟨24, _⟩, ⟨25, _⟩ => if 311 ≤ u.val ∧ u.val < 318 then (if u.val < 314 then (if u.val < 312 then 2 else (if u.val < 313 then 0 else 1)) else (if u.val < 316 then (if u.val < 315 then 1 else 3) else (if u.val < 317 then 3 else 2))) else 0
  | ⟨26, _⟩, ⟨25, _⟩ => if 311 ≤ u.val ∧ u.val < 318 then (if u.val < 314 then (if u.val < 312 then 0 else (if u.val < 313 then 2 else 1)) else (if u.val < 316 then (if u.val < 315 then 2 else 2) else (if u.val < 317 then 1 else 2))) else 0
  | ⟨3, _⟩, ⟨26, _⟩ => if 318 ≤ u.val ∧ u.val < 333 then (if u.val < 325 then (if u.val < 321 then (if u.val < 319 then 3 else (if u.val < 320 then 5 else 4)) else (if u.val < 323 then (if u.val < 322 then 5 else 5) else (if u.val < 324 then 3 else 4))) else (if u.val < 329 then (if u.val < 327 then (if u.val < 326 then 4 else 0) else (if u.val < 328 then 2 else 1)) else (if u.val < 331 then (if u.val < 330 then 2 else 2) else (if u.val < 332 then 1 else 2)))) else 0
  | ⟨25, _⟩, ⟨26, _⟩ => if 318 ≤ u.val ∧ u.val < 333 then (if u.val < 325 then (if u.val < 321 then (if u.val < 319 then 3 else (if u.val < 320 then 0 else 2)) else (if u.val < 323 then (if u.val < 322 then 1 else 2) else (if u.val < 324 then 2 else 1))) else (if u.val < 329 then (if u.val < 327 then (if u.val < 326 then 2 else 5) else (if u.val < 328 then 4 else 5)) else (if u.val < 331 then (if u.val < 330 then 5 else 3) else (if u.val < 332 then 4 else 4)))) else 0
  | ⟨27, _⟩, ⟨26, _⟩ => if 318 ≤ u.val ∧ u.val < 333 then (if u.val < 325 then (if u.val < 321 then (if u.val < 319 then 0 else (if u.val < 320 then 3 else 1)) else (if u.val < 323 then (if u.val < 322 then 2 else 2) else (if u.val < 324 then 4 else 4))) else (if u.val < 329 then (if u.val < 327 then (if u.val < 326 then 3 else 3) else (if u.val < 328 then 1 else 2)) else (if u.val < 331 then (if u.val < 330 then 2 else 4) else (if u.val < 332 then 4 else 3)))) else 0
  | ⟨20, _⟩, ⟨27, _⟩ => if 333 ≤ u.val ∧ u.val < 348 then (if u.val < 340 then (if u.val < 336 then (if u.val < 334 then 0 else (if u.val < 335 then 3 else 1)) else (if u.val < 338 then (if u.val < 337 then 2 else 2) else (if u.val < 339 then 4 else 4))) else (if u.val < 344 then (if u.val < 342 then (if u.val < 341 then 3 else 3) else (if u.val < 343 then 1 else 2)) else (if u.val < 346 then (if u.val < 345 then 2 else 4) else (if u.val < 347 then 4 else 3)))) else 0
  | ⟨26, _⟩, ⟨27, _⟩ => if 333 ≤ u.val ∧ u.val < 348 then (if u.val < 340 then (if u.val < 336 then (if u.val < 334 then 3 else (if u.val < 335 then 0 else 2)) else (if u.val < 338 then (if u.val < 337 then 1 else 2) else (if u.val < 339 then 2 else 1))) else (if u.val < 344 then (if u.val < 342 then (if u.val < 341 then 2 else 5) else (if u.val < 343 then 4 else 5)) else (if u.val < 346 then (if u.val < 345 then 5 else 3) else (if u.val < 347 then 4 else 4)))) else 0
  | ⟨28, _⟩, ⟨27, _⟩ => if 333 ≤ u.val ∧ u.val < 348 then (if u.val < 340 then (if u.val < 336 then (if u.val < 334 then 3 else (if u.val < 335 then 5 else 4)) else (if u.val < 338 then (if u.val < 337 then 5 else 5) else (if u.val < 339 then 3 else 4))) else (if u.val < 344 then (if u.val < 342 then (if u.val < 341 then 4 else 0) else (if u.val < 343 then 2 else 1)) else (if u.val < 346 then (if u.val < 345 then 2 else 2) else (if u.val < 347 then 1 else 2)))) else 0
  | ⟨7, _⟩, ⟨28, _⟩ => if 348 ≤ u.val ∧ u.val < 355 then (if u.val < 351 then (if u.val < 349 then 2 else (if u.val < 350 then 3 else 3)) else (if u.val < 353 then (if u.val < 352 then 2 else 0) else (if u.val < 354 then 1 else 1))) else 0
  | ⟨27, _⟩, ⟨28, _⟩ => if 348 ≤ u.val ∧ u.val < 355 then (if u.val < 351 then (if u.val < 349 then 2 else (if u.val < 350 then 0 else 1)) else (if u.val < 353 then (if u.val < 352 then 1 else 3) else (if u.val < 354 then 3 else 2))) else 0
  | ⟨29, _⟩, ⟨28, _⟩ => if 348 ≤ u.val ∧ u.val < 355 then (if u.val < 351 then (if u.val < 349 then 0 else (if u.val < 350 then 2 else 1)) else (if u.val < 353 then (if u.val < 352 then 2 else 2) else (if u.val < 354 then 1 else 2))) else 0
  | ⟨0, _⟩, ⟨29, _⟩ => if 355 ≤ u.val ∧ u.val < 370 then (if u.val < 362 then (if u.val < 358 then (if u.val < 356 then 0 else (if u.val < 357 then 3 else 1)) else (if u.val < 360 then (if u.val < 359 then 2 else 2) else (if u.val < 361 then 4 else 4))) else (if u.val < 366 then (if u.val < 364 then (if u.val < 363 then 3 else 3) else (if u.val < 365 then 1 else 2)) else (if u.val < 368 then (if u.val < 367 then 2 else 4) else (if u.val < 369 then 4 else 3)))) else 0
  | ⟨12, _⟩, ⟨29, _⟩ => if 355 ≤ u.val ∧ u.val < 370 then (if u.val < 362 then (if u.val < 358 then (if u.val < 356 then 3 else (if u.val < 357 then 5 else 4)) else (if u.val < 360 then (if u.val < 359 then 5 else 5) else (if u.val < 361 then 3 else 4))) else (if u.val < 366 then (if u.val < 364 then (if u.val < 363 then 4 else 0) else (if u.val < 365 then 2 else 1)) else (if u.val < 368 then (if u.val < 367 then 2 else 2) else (if u.val < 369 then 1 else 2)))) else 0
  | ⟨28, _⟩, ⟨29, _⟩ => if 355 ≤ u.val ∧ u.val < 370 then (if u.val < 362 then (if u.val < 358 then (if u.val < 356 then 3 else (if u.val < 357 then 0 else 2)) else (if u.val < 360 then (if u.val < 359 then 1 else 2) else (if u.val < 361 then 2 else 1))) else (if u.val < 366 then (if u.val < 364 then (if u.val < 363 then 2 else 5) else (if u.val < 365 then 4 else 5)) else (if u.val < 368 then (if u.val < 367 then 5 else 3) else (if u.val < 369 then 4 else 4)))) else 0
  | _, _ => 0

private lemma baseAdj_eq_true_iff (a b : Fin 30) : baseAdj a b = true ↔ ∃ i : Fin 3, baseRot a i = b := by
  constructor
  · intro h; simp only [baseAdj, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (h | h) | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
  · rintro ⟨⟨i, hi⟩, rfl⟩
    match i, hi with
    | 0, _ => simp [baseAdj, baseRot]
    | 1, _ => simp [baseAdj, baseRot]
    | 2, _ => simp [baseAdj, baseRot]

private lemma baseRot_ne_self : ∀ (b : Fin 30) (i : Fin 3), baseRot b i ≠ b := by decide
private lemma baseAdj_irrefl (b : Fin 30) : baseAdj b b = false := by
  cases h : baseAdj b b with
  | false => rfl
  | true => rcases (baseAdj_eq_true_iff b b).mp h with ⟨i, hi⟩; exact absurd hi (baseRot_ne_self b i)
private lemma baseAdj_symm_dart : ∀ (b : Fin 30) (i : Fin 3), baseAdj (baseRot b i) b = true := by decide
private lemma baseAdj_symm {a b : Fin 30} (h : baseAdj a b = true) : baseAdj b a = true := by
  rcases (baseAdj_eq_true_iff a b).mp h with ⟨i, rfl⟩; exact baseAdj_symm_dart a i
private lemma block_card_eq : ∀ b : Fin 30, (Finset.univ.filter (fun v : Fin 370 => block v = b)).card = blockCard b := by decide
private lemma inter_block_dart_spec : ∀ (u : Fin 370) (i : Fin 3), block u ≠ block (rot u i) → baseAdj (block u) (block (rot u i)) = true ∧ u = port (block u) (block (rot u i)) ∧ rot u i = port (block (rot u i)) (block u) := by decide
private lemma inter_block_adj_spec {u v : Fin 370} (h : deVallibusF5_370.Adj u v) (hne : block u ≠ block v) : baseAdj (block u) (block v) = true ∧ u = port (block u) (block v) ∧ v = port (block v) (block u) := by
  rcases (adj_iff_exists_rot u v).mp h with ⟨i, rfl⟩; exact inter_block_dart_spec u i hne
private lemma cornerPot_start_dart : ∀ (b : Fin 30) (i : Fin 3), cornerPot (baseRot b i) b (port b (baseRot b i)) = 0 := by decide
private lemma cornerPot_end_dart : ∀ (b : Fin 30) (i j : Fin 3), i ≠ j → cornerMin (baseRot b i) b (baseRot b j) ≤ cornerPot (baseRot b i) b (port b (baseRot b j)) := by decide
set_option maxHeartbeats 2000000 in
private lemma cornerPot_lipschitz_dart : ∀ (b : Fin 30) (k : Fin 3) (u : Fin 370) (i : Fin 3), block u = b → block (rot u i) = b → cornerPot (baseRot b k) b (rot u i) ≤ cornerPot (baseRot b k) b u + 1 := by decide
private lemma cornerMin_ge_minStep_dart : ∀ (b : Fin 30) (i j : Fin 3), i ≠ j → 3 ≤ 1 + cornerMin (baseRot b i) b (baseRot b j) := by decide

private lemma intra_block_walk_ge_cornerMin {a b c : Fin 30} {u v : Fin 370}
    (hab : baseAdj a b = true) (hbc : baseAdj b c = true) (hac : a ≠ c)
    (hu : u = port b a) (hv : v = port b c) (w : deVallibusF5_370.Walk u v)
    (hstay : ∀ z ∈ w.support, block z = b) : cornerMin a b c ≤ w.length := by
  rcases (baseAdj_eq_true_iff b a).mp (baseAdj_symm hab) with ⟨ia, rfl⟩
  rcases (baseAdj_eq_true_iff b c).mp hbc with ⟨ic, rfl⟩
  have hiaic : ia ≠ ic := fun h => hac (by rw [h])
  have hlip : ∀ x y : Fin 370, deVallibusF5_370.Adj x y → block x = b → block y = b → cornerPot (baseRot b ia) b y ≤ cornerPot (baseRot b ia) b x + 1 := by
    intro x y hxy hx hy; rcases (adj_iff_exists_rot x y).mp hxy with ⟨i, rfl⟩; exact cornerPot_lipschitz_dart b ia x i hx hy
  have hpot := walk_length_ge_potential (fun z => block z = b) (cornerPot (baseRot b ia) b) hlip w hstay
  have hs : cornerPot (baseRot b ia) b u = 0 := hu ▸ cornerPot_start_dart b ia
  have he : cornerMin (baseRot b ia) b (baseRot b ic) ≤ cornerPot (baseRot b ia) b v := hv ▸ cornerPot_end_dart b ia ic hiaic
  omega

/-! ### 4.2 Universal Crossing-Cycle Decomposition & Simple Base-Cycle Theorem -/

private inductive ExitSplit {u v : Fin 370} (w : deVallibusF5_370.Walk u v) where
  | stays (h : ∀ z ∈ w.support, block z = block u)
  | exits (p q : Fin 370) (w1 : deVallibusF5_370.Walk u p) (h : deVallibusF5_370.Adj p q) (w2 : deVallibusF5_370.Walk q v)
      (heq : w = w1.append (.cons h w2))
      (hstay : ∀ z ∈ w1.support, block z = block u)
      (hdiff : block p ≠ block q)

private def splitAtFirstExit : ∀ {u v : Fin 370} (w : deVallibusF5_370.Walk u v), ExitSplit w
  | u, _, .nil => .stays (by simp)
  | u, v, .cons (v := y) h w' =>
    if hdiff : block u ≠ block y then
      .exits u y .nil h w' rfl (by simp) hdiff
    else
      have heqB : block u = block y := Decidable.not_not.mp hdiff
      match splitAtFirstExit w' with
      | .stays hs => .stays (by
          intro z hz; simp only [Walk.support_cons, List.mem_cons] at hz
          rcases hz with rfl | hz
          · rfl
          · exact (hs z hz).trans heqB.symm)
      | .exits p q w1 hc w2 heq hs hd =>
        .exits p q (.cons h w1) hc w2 (by simp [heq]) (by
          intro z hz; simp only [Walk.support_cons, List.mem_cons] at hz
          rcases hz with rfl | hz
          · rfl
          · exact (hs z hz).trans heqB.symm) hd

private def interEdge (a b : Fin 30) : Sym2 (Fin 370) := s(port a b, port b a)
private def interEdges : Fin 30 → List (Fin 30) → List (Sym2 (Fin 370))
  | _, [] => []
  | prevB, b :: rest => interEdge prevB b :: interEdges b rest

private lemma interEdges_length (prevB : Fin 30) (bs : List (Fin 30)) : (interEdges prevB bs).length = bs.length := by
  induction bs generalizing prevB with
  | nil => rfl
  | cons b tl ih => simp [interEdges, ih]

private lemma interEdges_getElem (prevB : Fin 30) (bs : List (Fin 30)) (t : ℕ) (ht : t < bs.length) :
    (interEdges prevB bs)[t]'(by rw [interEdges_length]; exact ht) = interEdge (if _h0 : t = 0 then prevB else bs[t - 1]'(by omega)) (bs[t]'ht) := by
  induction bs generalizing prevB t with
  | nil => simp at ht
  | cons b tl ih =>
    cases t with
    | zero => simp [interEdges]
    | succ k =>
      cases k with
      | zero => simpa [interEdges] using ih b 0 (by simpa using ht)
      | succ m => simpa [interEdges] using ih b (m + 1) (by simpa using ht)

private lemma interEdge_symm (a b : Fin 30) : interEdge a b = interEdge b a := Sym2.eq_swap

private lemma cycle_blocks_nodup (bs : List (Fin 30)) (hne : bs ≠ [])
    (hadj : ∀ t : ℕ, (ht : t < bs.length) → baseAdj (bs[t]'ht) (bs[(t + 1) % bs.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hne))) = true)
    (he_nd : (interEdges (bs[bs.length - 1]'(by have := List.length_pos_of_ne_nil hne; omega)) bs).Nodup) : bs.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij
  dsimp at hij
  by_contra hne_ij
  have hne_val : i ≠ j := fun h => hne_ij (Fin.ext h)
  have hpos : 0 < bs.length := List.length_pos_of_ne_nil hne
  wlog hlt : i < j generalizing i j
  · exact this j hj i hi hij.symm (Ne.symm hne_ij) (Ne.symm hne_val) (by omega)
  set r := bs.length
  set b := bs[i]'hi
  set lastB := bs[r - 1]'(by omega)
  set E := interEdges lastB bs
  have hElen : E.length = r := interEdges_length lastB bs
  have hstep_ne : ∀ t (ht : t < r), bs[t]'ht ≠ bs[(t + 1) % r]'(Nat.mod_lt _ hpos) := by
    intro t ht heq; have h1 := hadj t ht
    rw [heq, baseAdj_irrefl] at h1; exact Bool.false_ne_true h1
  have hr2 : 2 ≤ r := by omega
  have hj_ne_i1 : j ≠ i + 1 := by
    intro heq; subst heq
    have hmod : (i + 1) % r = i + 1 := Nat.mod_eq_of_lt hj
    exact hstep_ne i hi (by simpa [hmod] using hij)
  have hnot_wrap : ¬ (i = 0 ∧ j = r - 1) := by
    rintro ⟨rfl, rfl⟩
    have hmod : (r - 1 + 1) % r = 0 := by rw [Nat.sub_add_cancel hpos, Nat.mod_self]
    exact hstep_ne (r - 1) (by omega) (by simpa [hmod] using hij.symm)
  let p1 := i
  let p2 := (i + 1) % r
  let p3 := j
  let p4 := (j + 1) % r
  have hp2_eq : p2 = i + 1 := Nat.mod_eq_of_lt (by omega)
  have hp1_lt : p1 < E.length := by omega
  have hp2_lt : p2 < E.length := by rw [hElen]; exact Nat.mod_lt _ hpos
  have hp3_lt : p3 < E.length := by omega
  have hp4_lt : p4 < E.length := by rw [hElen]; exact Nat.mod_lt _ hpos
  have h12 : p1 ≠ p2 := by omega
  have h13 : p1 ≠ p3 := by omega
  have h23 : p2 ≠ p3 := by omega
  have h34 : p3 ≠ p4 := by
    by_cases hlast : j + 1 = r
    · have : p4 = 0 := by dsimp [p4]; rw [hlast, Nat.mod_self]
      omega
    · have : p4 = j + 1 := Nat.mod_eq_of_lt (by omega)
      omega
  have h14 : p1 ≠ p4 := by
    by_cases hlast : j + 1 = r
    · have : p4 = 0 := by dsimp [p4]; rw [hlast, Nat.mod_self]
      intro h; apply hnot_wrap; exact ⟨by omega, by omega⟩
    · have : p4 = j + 1 := Nat.mod_eq_of_lt (by omega)
      omega
  have h24 : p2 ≠ p4 := by
    by_cases hlast : j + 1 = r
    · have : p4 = 0 := by dsimp [p4]; rw [hlast, Nat.mod_self]
      omega
    · have : p4 = j + 1 := Nat.mod_eq_of_lt (by omega)
      omega
  have hprev_adj : ∀ (t : ℕ) (ht : t < r), baseAdj (bs[t]'ht) (if h0 : t = 0 then lastB else bs[t - 1]'(by omega)) = true := by
    intro t ht; split_ifs with h0
    · subst h0; have h1 := hadj (r - 1) (by omega)
      have hmod : (r - 1 + 1) % bs.length = 0 := by rw [Nat.sub_add_cancel hpos, Nat.mod_self]
      exact baseAdj_symm (by simpa only [hmod] using h1)
    · have h1 := hadj (t - 1) (by omega)
      have hmod : (t - 1 + 1) % bs.length = t := by rw [Nat.sub_add_cancel (by omega)]; exact Nat.mod_eq_of_lt ht
      exact baseAdj_symm (by simpa only [hmod] using h1)
  have hget_in : ∀ (t : ℕ) (ht : t < r), bs[t]'ht = b → ∃ s : Fin 3, E[t]'(by omega) = interEdge b (baseRot b s) := by
    intro t ht htb; have h1 := hprev_adj t ht; rw [htb] at h1
    rcases (baseAdj_eq_true_iff b _).mp h1 with ⟨s, hs⟩
    refine ⟨s, ?_⟩; rw [interEdges_getElem lastB bs t ht, htb, hs, interEdge_symm]
  have hget_out : ∀ (t : ℕ) (ht : t < r), bs[t]'ht = b → ∃ s : Fin 3, E[(t + 1) % r]'(by rw [hElen]; exact Nat.mod_lt _ hpos) = interEdge b (baseRot b s) := by
    intro t ht htb; have h1 := hadj t ht; rw [htb] at h1
    rcases (baseAdj_eq_true_iff b _).mp h1 with ⟨s, hs⟩
    refine ⟨s, ?_⟩; rw [interEdges_getElem lastB bs ((t + 1) % r) (Nat.mod_lt _ hpos)]
    by_cases hlast : t + 1 = r
    · have hmod : (t + 1) % r = 0 := by rw [hlast, Nat.mod_self]
      have hprev_eq : (if h0 : (t + 1) % r = 0 then lastB else bs[(t + 1) % r - 1]'(by omega)) = b := by
        rw [dif_pos hmod]; dsimp [lastB]; convert htb using 2; omega
      rw [hprev_eq, hs]
    · have hmod : (t + 1) % r = t + 1 := Nat.mod_eq_of_lt (by omega)
      have hprev_eq : (if h0 : (t + 1) % r = 0 then lastB else bs[(t + 1) % r - 1]'(by omega)) = b := by
        rw [dif_neg (by omega)]; convert htb using 2; omega
      rw [hprev_eq, hs]
  obtain ⟨s1, hs1⟩ := hget_in i hi rfl
  obtain ⟨s2, hs2⟩ := hget_out i hi rfl
  obtain ⟨s3, hs3⟩ := hget_in j hj hij.symm
  obtain ⟨s4, hs4⟩ := hget_out j hj hij.symm
  have hnd_inj := (List.nodup_iff_injective_getElem.mp he_nd)
  have hneq : ∀ (a c : ℕ) (ha : a < E.length) (hc : c < E.length), a ≠ c → E[a]'ha ≠ E[c]'hc := by
    intro a c ha hc hne_ac heq; exact hne_ac (congrArg Fin.val (hnd_inj (a₁ := ⟨a, ha⟩) (a₂ := ⟨c, hc⟩) heq))
  have hs12 : s1 ≠ s2 := fun h => hneq p1 p2 hp1_lt hp2_lt h12 (by rw [hs1, hs2, h])
  have hs13 : s1 ≠ s3 := fun h => hneq p1 p3 hp1_lt hp3_lt h13 (by rw [hs1, hs3, h])
  have hs14 : s1 ≠ s4 := fun h => hneq p1 p4 hp1_lt hp4_lt h14 (by rw [hs1, hs4, h])
  have hs23 : s2 ≠ s3 := fun h => hneq p2 p3 hp2_lt hp3_lt h23 (by rw [hs2, hs3, h])
  have hs24 : s2 ≠ s4 := fun h => hneq p2 p4 hp2_lt hp4_lt h24 (by rw [hs2, hs4, h])
  have hs34 : s3 ≠ s4 := fun h => hneq p3 p4 hp3_lt hp4_lt h34 (by rw [hs3, hs4, h])
  have : s1.val < 3 ∧ s2.val < 3 ∧ s3.val < 3 ∧ s4.val < 3 := ⟨s1.isLt, s2.isLt, s3.isLt, s4.isLt⟩
  have h12v : s1.val ≠ s2.val := fun h => hs12 (Fin.ext h)
  have h13v : s1.val ≠ s3.val := fun h => hs13 (Fin.ext h)
  have h14v : s1.val ≠ s4.val := fun h => hs14 (Fin.ext h)
  have h23v : s2.val ≠ s3.val := fun h => hs23 (Fin.ext h)
  have h24v : s2.val ≠ s4.val := fun h => hs24 (Fin.ext h)
  have h34v : s3.val ≠ s4.val := fun h => hs34 (Fin.ext h)
  omega

private def segsValid (prevB : Fin 30) : List (Fin 30 × ℕ) → Fin 30 → Prop
  | [], _ => True
  | [(b, l)], nextB =>
      baseAdj prevB b = true ∧ baseAdj b nextB = true ∧ prevB ≠ nextB ∧ cornerMin prevB b nextB ≤ l
  | (b, l) :: (b', l') :: rest, nextB =>
      baseAdj prevB b = true ∧ baseAdj b b' = true ∧ prevB ≠ b' ∧ cornerMin prevB b b' ≤ l ∧ segsValid b ((b', l') :: rest) nextB

private lemma decompose_walk_blocks :
    ∀ (n : ℕ) {u v : Fin 370} (w : deVallibusF5_370.Walk u v), w.length ≤ n →
    ∀ (prevB nextB : Fin 30),
      baseAdj prevB (block u) = true → baseAdj (block v) nextB = true →
      u = port (block u) prevB → v = port (block v) nextB →
      w.support.Nodup → w.edges.Nodup →
      interEdge prevB (block u) ∉ w.edges → interEdge (block v) nextB ∉ w.edges →
      (block u = block v → prevB ≠ nextB) →
      ∃ (segs : List (Fin 30 × ℕ)),
        segs ≠ [] ∧ (segs.map Prod.fst).head? = some (block u) ∧ (segs.map Prod.fst).getLast? = some (block v) ∧
        (segs.map (fun x => 1 + x.2)).sum = 1 + w.length ∧ segsValid prevB segs nextB ∧
        (interEdges prevB (segs.map Prod.fst)).Sublist (interEdge prevB (block u) :: w.edges) := by
  intro n; induction n with
  | zero =>
    intro u v w hlen prevB nextB hprev hnext hu hv hsnd _ _ _ hne_same
    cases w with
    | nil =>
      have hne : prevB ≠ nextB := hne_same rfl
      have hmin := intra_block_walk_ge_cornerMin hprev hnext hne hu hv Walk.nil (by simp)
      exact ⟨[(block u, 0)], by simp, rfl, rfl, by simp, ⟨hprev, hnext, hne, hmin⟩, by simp [interEdges]⟩
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro u v w hlen prevB nextB hprev hnext hu hv hsnd hnd hnotprev hnotnext hne_same
    cases hsp : splitAtFirstExit w with
    | stays hstay =>
      have hbv : block v = block u := hstay v (Walk.end_mem_support w)
      have hne : prevB ≠ nextB := hne_same hbv.symm
      have hmin := intra_block_walk_ge_cornerMin hprev (hbv ▸ hnext) hne hu (hbv ▸ hv) w hstay
      exact ⟨[(block u, w.length)], by simp, rfl, by simp [hbv], by simp, ⟨hprev, hbv ▸ hnext, hne, hmin⟩, by simp [interEdges]⟩
    | exits p q w1 h w2 heq hstay hdiff =>
      have hbp : block p = block u := hstay p (Walk.end_mem_support w1)
      obtain ⟨hq, hp_eq, hq_eq⟩ := inter_block_adj_spec h hdiff
      have hq' : baseAdj (block u) (block q) = true := hbp ▸ hq
      have hp_eq' : p = port (block u) (block q) := hbp ▸ hp_eq
      have hq_eq' : q = port (block q) (block u) := hbp ▸ hq_eq
      have hedges : w.edges = w1.edges ++ s(p, q) :: w2.edges := by rw [heq, Walk.edges_append, Walk.edges_cons]
      have hlen_eq : w.length = w1.length + (1 + w2.length) := by rw [heq, Walk.length_append, Walk.length_cons]; omega
      have hsup : w.support = w1.support ++ w2.support := by rw [heq, Walk.support_append, Walk.support_cons, List.tail_cons]
      have hsnd_w1 : w1.support.Nodup := (List.nodup_append.mp (hsup ▸ hsnd)).1
      have hsnd_w2 : w2.support.Nodup := (List.nodup_append.mp (hsup ▸ hsnd)).2.1
      have hnd_rest : (s(p, q) :: w2.edges).Nodup := (List.nodup_append.mp (hedges ▸ hnd)).2.1
      have hnd_w2 : w2.edges.Nodup := (List.nodup_cons.mp hnd_rest).2
      have hnot_pq_w2 : s(p, q) ∉ w2.edges := (List.nodup_cons.mp hnd_rest).1
      have hspq : s(p, q) = interEdge (block u) (block q) := congrArg₂ (fun a b => s(a, b)) hp_eq' hq_eq'
      have hprev_ne_q : prevB ≠ block q := by
        intro he; apply hnotprev; rw [hedges, List.mem_append]; right; rw [hspq, ← he, interEdge_symm]; exact List.mem_cons_self
      have hnot_next_w2 : interEdge (block v) nextB ∉ w2.edges := by
        intro hm; apply hnotnext; rw [hedges, List.mem_append]; right; exact List.mem_cons_of_mem _ hm
      have hne_same_w2 : block q = block v → block u ≠ nextB := by
        intro hbv hbu; apply hnotnext; rw [hedges, List.mem_append]; right; rw [hspq, hbv, hbu, interEdge_symm]; exact List.mem_cons_self
      have hnot_uq_w2 : interEdge (block u) (block q) ∉ w2.edges := hspq ▸ hnot_pq_w2
      obtain ⟨segs2, hne2, hhead2, hlast2, hsum2, hval2, hsub2⟩ :=
        ih w2 (by omega) (block u) nextB hq' hnext hq_eq' hv hsnd_w2 hnd_w2 hnot_uq_w2 hnot_next_w2 hne_same_w2
      have hw1_min := intra_block_walk_ge_cornerMin hprev hq' hprev_ne_q hu hp_eq' w1 hstay
      cases hs2_eq : segs2 with
      | nil => exact absurd hs2_eq hne2
      | cons s2 tl2 =>
        rcases s2 with ⟨bq, lq⟩
        have hbq : bq = block q := by rw [hs2_eq] at hhead2; simpa using hhead2
        subst hbq
        refine ⟨(block u, w1.length) :: (block q, lq) :: tl2, by simp, rfl, ?_, ?_, ?_, ?_⟩
        · simpa [hs2_eq] using hlast2
        · rw [hs2_eq] at hsum2; simp only [List.map_cons, List.sum_cons] at hsum2 ⊢; omega
        · rw [hs2_eq] at hval2; exact ⟨hprev, hq', hprev_ne_q, hw1_min, hval2⟩
        · rw [hs2_eq] at hsub2; simp only [List.map_cons, interEdges]
          apply List.Sublist.cons_cons; rw [hedges, hspq]; exact hsub2.trans (List.sublist_append_right _ _)

private lemma segsValid_sum_ge_minStep : ∀ (segs : List (Fin 30 × ℕ)) (prevB nextB : Fin 30), segsValid prevB segs nextB → 3 * segs.length ≤ (segs.map (fun x => 1 + x.2)).sum := by
  intro segs; induction segs with
  | nil => intro _ _ _; simp
  | cons s tl ih =>
    rcases s with ⟨b, l⟩; intro prevB nextB hval
    cases tl with
    | nil =>
      simp only [segsValid] at hval
      rcases (baseAdj_eq_true_iff b prevB).mp (baseAdj_symm hval.1) with ⟨ia, hia⟩
      rcases (baseAdj_eq_true_iff b nextB).mp hval.2.1 with ⟨ic, hic⟩
      have hne : ia ≠ ic := fun h => hval.2.2.1 (by rw [← hia, ← hic, h])
      have hm := cornerMin_ge_minStep_dart b ia ic hne; rw [hia, hic] at hm
      have hle : cornerMin prevB b nextB ≤ l := hval.2.2.2
      simp only [List.length_singleton, List.map_singleton, List.sum_singleton]; omega
    | cons s' tl' =>
      rcases s' with ⟨b', l'⟩; simp only [segsValid] at hval
      rcases (baseAdj_eq_true_iff b prevB).mp (baseAdj_symm hval.1) with ⟨ia, hia⟩
      rcases (baseAdj_eq_true_iff b b').mp hval.2.1 with ⟨ic, hic⟩
      have hne : ia ≠ ic := fun h => hval.2.2.1 (by rw [← hia, ← hic, h])
      have hm := cornerMin_ge_minStep_dart b ia ic hne; rw [hia, hic] at hm
      have hle : cornerMin prevB b b' ≤ l := hval.2.2.2.1
      have hih := ih b nextB hval.2.2.2.2
      simp only [List.length_cons, List.map_cons, List.sum_cons] at hih ⊢; omega

private def cycValid (segs : List (Fin 30 × ℕ)) : Prop :=
  ∃ hpos : 0 < segs.length, ∀ t : ℕ, (ht : t < segs.length) →
    let a := (segs[(t + segs.length - 1) % segs.length]'(Nat.mod_lt _ hpos)).1
    let b := (segs[t]'ht).1
    let l := (segs[t]'ht).2
    let c := (segs[(t + 1) % segs.length]'(Nat.mod_lt _ hpos)).1
    baseAdj a b = true ∧ baseAdj b c = true ∧ a ≠ c ∧ cornerMin a b c ≤ l

private lemma segsValid_to_cycValid (segs : List (Fin 30 × ℕ)) (prevB nextB : Fin 30) (hne : segs ≠ [])
    (hfirst : ∀ (h0 : 0 < segs.length), (segs[0]'h0).1 = nextB)
    (hlast : ∀ (h0 : 0 < segs.length), (segs[segs.length - 1]'(by omega)).1 = prevB)
    (hval : segsValid prevB segs nextB) : cycValid segs := by
  have hpos : 0 < segs.length := List.length_pos_of_ne_nil hne
  have hpt : ∀ (ls : List (Fin 30 × ℕ)) (pB nB : Fin 30), segsValid pB ls nB → ∀ (t : ℕ) (ht : t < ls.length),
      let a := if h0 : t = 0 then pB else (ls[t - 1]'(by omega)).1
      let b := (ls[t]'ht).1
      let l := (ls[t]'ht).2
      let c := if h1 : t + 1 < ls.length then (ls[t + 1]'h1).1 else nB
      baseAdj a b = true ∧ baseAdj b c = true ∧ a ≠ c ∧ cornerMin a b c ≤ l := by
    intro ls; induction ls with
    | nil => intro _ _ _ t ht; simp at ht
    | cons x tl ih =>
      rcases x with ⟨b, l⟩; intro pB nB hv t ht
      cases tl with
      | nil => have ht0 : t = 0 := by simp at ht; omega
               subst ht0; simpa [segsValid] using hv
      | cons x' tl' =>
        rcases x' with ⟨b', l'⟩; cases t with
        | zero => simp only [segsValid] at hv
                  simpa using (⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1⟩ : baseAdj pB b = true ∧ baseAdj b b' = true ∧ pB ≠ b' ∧ cornerMin pB b b' ≤ l)
        | succ k => simp only [segsValid] at hv
                    have hrec := ih b nB hv.2.2.2.2 k (by simpa using ht)
                    cases k with
                    | zero => simpa using hrec
                    | succ m => simpa using hrec
  refine ⟨hpos, fun t ht => ?_⟩
  have h0 := hpt segs prevB nextB hval t ht
  have ha : (if h : t = 0 then prevB else (segs[t - 1]'(by omega)).1) = (segs[(t + segs.length - 1) % segs.length]'(Nat.mod_lt _ hpos)).1 := by
    split_ifs with hz
    · subst hz; have hm : (0 + segs.length - 1) % segs.length = segs.length - 1 := by simp only [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
      rw [← hlast hpos]; simp only [hm]
    · have hm : (t + segs.length - 1) % segs.length = t - 1 := by
        have hadd : t + segs.length - 1 = (t - 1) + segs.length := by omega
        rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      simp only [hm]
  have hc : (if h : t + 1 < segs.length then (segs[t + 1]'h).1 else nextB) = (segs[(t + 1) % segs.length]'(Nat.mod_lt _ hpos)).1 := by
    split_ifs with hlt
    · have hm : (t + 1) % segs.length = t + 1 := Nat.mod_eq_of_lt hlt
      simp only [hm]
    · have hm : (t + 1) % segs.length = 0 := by have hteq : t + 1 = segs.length := (by omega); rw [hteq, Nat.mod_self]
      rw [← hfirst hpos]; simp only [hm]
  simpa only [ha, hc] using h0

private lemma cycValid_rotate (segs : List (Fin 30 × ℕ)) (h : cycValid segs) (k : ℕ) : cycValid (segs.rotate k) := by
  rcases h with ⟨hpos, hstep⟩
  have hlen : (segs.rotate k).length = segs.length := List.length_rotate segs k
  refine ⟨by omega, fun t ht => ?_⟩
  set r := segs.length; have ht' : t < r := by omega
  set idx := (t + k) % r; have hidx : idx < r := Nat.mod_lt _ hpos
  have h1 : (segs.rotate k)[t]'ht = segs[idx]'hidx := by rw [List.getElem_rotate]
  have h2 : (segs.rotate k)[(t + 1) % (segs.rotate k).length]'(Nat.mod_lt _ (by omega)) = segs[(idx + 1) % r]'(Nat.mod_lt _ hpos) := by
    rw [List.getElem_rotate]; congr 1; rw [hlen]; dsimp [idx]
    rw [Nat.mod_add_mod, Nat.mod_add_mod]; congr 1; omega
  have h3 : (segs.rotate k)[(t + (segs.rotate k).length - 1) % (segs.rotate k).length]'(Nat.mod_lt _ (by omega)) = segs[(idx + r - 1) % r]'(Nat.mod_lt _ hpos) := by
    rw [List.getElem_rotate]; congr 1; rw [hlen]; dsimp [idx]
    have hmod_step : ∀ a b : ℕ, (a + r - 1 + b) % r = ((a + b) % r + r - 1) % r := by
      intro a b
      have ha1 : (a + r - 1 + b) + 1 = (a + b) + r := by omega
      have hb1 : ((a + b) % r + r - 1) + 1 = (a + b) % r + r := by omega
      have h3 : ((a + r - 1 + b) + 1) % r = (((a + b) % r + r - 1) + 1) % r := by
        rw [ha1, hb1, Nat.add_mod_right, Nat.add_mod_right, Nat.mod_mod]
      have hx := Nat.mod_lt (a + r - 1 + b) hpos
      have hy := Nat.mod_lt ((a + b) % r + r - 1) hpos
      rw [Nat.add_mod, Nat.add_mod ((a + b) % r + r - 1)] at h3
      by_cases hxr : (a + r - 1 + b) % r + 1 < r <;> by_cases hyr : ((a + b) % r + r - 1) % r + 1 < r
      · have h1m : 1 % r = 1 := Nat.mod_eq_of_lt (by omega)
        rw [h1m, Nat.mod_eq_of_lt hxr, Nat.mod_eq_of_lt hyr] at h3; omega
      · have h1m : 1 % r = 1 := Nat.mod_eq_of_lt (by omega)
        have hyeq : ((a + b) % r + r - 1) % r + 1 = r := by omega
        rw [h1m, Nat.mod_eq_of_lt hxr, hyeq, Nat.mod_self] at h3; omega
      · have h1m : 1 % r = 1 := Nat.mod_eq_of_lt (by omega)
        have hxeq : (a + r - 1 + b) % r + 1 = r := by omega
        rw [h1m, hxeq, Nat.mod_self, Nat.mod_eq_of_lt hyr] at h3; omega
      · omega
    rw [Nat.mod_add_mod]; exact hmod_step t k
  simpa only [h1, h2, h3] using hstep idx hidx

private lemma exists_min_index (l : List (Fin 30 × ℕ)) (hpos : 0 < l.length) :
    ∃ (k : ℕ) (hk : k < l.length), ∀ j : ℕ, (hj : j < l.length) → (l[k]'hk).1.val ≤ (l[j]'hj).1.val := by
  induction l with
  | nil => simp at hpos
  | cons x tl ih =>
    cases tl with
    | nil => exact ⟨0, by simp, fun j hj => by have hj0 : j = 0 := (by simp at hj; omega); subst hj0; exact le_rfl⟩
    | cons y tl' =>
      obtain ⟨k, hk, hmin⟩ := ih (by simp)
      by_cases hxy : x.1.val ≤ ((y :: tl')[k]'hk).1.val
      · refine ⟨0, by simp, fun j hj => ?_⟩
        cases j with
        | zero => exact le_rfl
        | succ j' => exact hxy.trans (hmin j' (by simpa using hj))
      · refine ⟨k + 1, by simp only [List.length_cons] at hk ⊢; omega, fun j hj => ?_⟩
        cases j with
        | zero => simp; omega
        | succ j' => simpa using hmin j' (by simpa using hj)

private lemma crossing_cycle_canonical_segs {u : Fin 370} (p : deVallibusF5_370.Walk u u) (hp : p.IsCycle)
    (hcross : ∃ w ∈ p.support, block w ≠ block u) :
    ∃ (segs : List (Fin 30 × ℕ)),
      3 ≤ segs.length ∧ (segs.map Prod.fst).Nodup ∧ cycValid segs ∧
      (segs.map (fun x => 1 + x.2)).sum = p.length ∧ 3 * segs.length ≤ p.length ∧
      (∀ j : ℕ, (hj : j < segs.length) → j ≠ 0 → (segs[0]'(by omega)).1.val < (segs[j]'hj).1.val) := by
  cases hsp : splitAtFirstExit p with
  | stays hstay => rcases hcross with ⟨w, hw, hne⟩; exact absurd (hstay w hw) hne
  | exits x y w1 h0 w2 heq _ hdiff =>
    let r : deVallibusF5_370.Walk y x := w2.append w1
    have hlen_p : p.length = 1 + r.length := by
      rw [heq, Walk.length_append, Walk.length_cons]; simp [r, Walk.length_append]; omega
    have hedges_perm : (s(x, y) :: r.edges).Perm p.edges := by
      simp only [r, heq, Walk.edges_append, Walk.edges_cons]
      simpa using List.perm_append_comm (l₁ := s(x, y) :: w2.edges) (l₂ := w1.edges)
    have hnd_q : (s(x, y) :: r.edges).Nodup := hedges_perm.nodup_iff.mpr hp.edges_nodup
    have hnd_r : r.edges.Nodup := (List.nodup_cons.mp hnd_q).2
    have hnot_xy_r : s(x, y) ∉ r.edges := (List.nodup_cons.mp hnd_q).1
    have hsup_perm : r.support.Perm p.support.tail := by
      have hp_sup : p.support = w1.support ++ w2.support := by
        rw [heq, Walk.support_append, Walk.support_cons, List.tail_cons]
      have hp_tail : p.support.tail = w1.support.tail ++ w2.support := by
        rw [hp_sup, ← Walk.cons_tail_support w1]; rfl
      have hr_sup : r.support = w2.support ++ w1.support.tail := Walk.support_append w2 w1
      rw [hr_sup, hp_tail]; exact List.perm_append_comm
    have hsnd_r : r.support.Nodup := hsup_perm.nodup_iff.mpr hp.support_nodup
    obtain ⟨hq_xy, hx_eq, hy_eq⟩ := inter_block_adj_spec h0 hdiff
    have hsxy : s(x, y) = interEdge (block x) (block y) := congrArg₂ (fun a b => s(a, b)) hx_eq hy_eq
    have hnot_prev : interEdge (block x) (block y) ∉ r.edges := hsxy ▸ hnot_xy_r
    have hne_same : block y = block x → block x ≠ block y := fun h => absurd h.symm hdiff
    obtain ⟨segs0, hne0, hhead0, hlast0, hsum0, hval0, hsub0⟩ :=
      decompose_walk_blocks r.length r le_rfl (block x) (block y) hq_xy hq_xy hy_eq hx_eq hsnd_r hnd_r hnot_prev hnot_prev hne_same
    have hpos0 : 0 < segs0.length := List.length_pos_of_ne_nil hne0
    have hfirst0 : ∀ (h0 : 0 < segs0.length), (segs0[0]'h0).1 = block y := by
      intro h0; have := @List.head?_eq_getElem? _ (segs0.map Prod.fst)
      rw [hhead0, List.getElem?_eq_getElem (by simp; omega)] at this
      simpa using Option.some.inj this.symm
    have hlast0_eq : ∀ (h0 : 0 < segs0.length), (segs0[segs0.length - 1]'(by omega)).1 = block x := by
      intro h0; have := @List.getLast?_eq_getElem? _ (segs0.map Prod.fst)
      rw [hlast0, List.getElem?_eq_getElem (by simp; omega)] at this
      simpa using Option.some.inj this.symm
    have hcyc0 := segsValid_to_cycValid segs0 (block x) (block y) hne0 hfirst0 hlast0_eq hval0
    have hmin_step0 := segsValid_sum_ge_minStep segs0 (block x) (block y) hval0
    have hbs0_nd : (segs0.map Prod.fst).Nodup := by
      have hne_bs : segs0.map Prod.fst ≠ [] := by simpa using hne0
      have hlast_bs : (segs0.map Prod.fst)[(segs0.map Prod.fst).length - 1]'(by simp; omega) = block x := by simpa using hlast0_eq hpos0
      have he_nd : (interEdges (block x) (segs0.map Prod.fst)).Nodup := hsub0.nodup (hsxy ▸ hnd_q)
      apply cycle_blocks_nodup (segs0.map Prod.fst) hne_bs
      · intro t ht; rcases hcyc0 with ⟨_, hst⟩; simpa using (hst t (by simpa using ht)).2.1
      · simpa only [hlast_bs] using he_nd
    have hlen3 : 3 ≤ segs0.length := by
      rcases hcyc0 with ⟨_, hst⟩; have h0 := hst 0 hpos0; by_contra hlt3
      have h12 : segs0.length = 1 ∨ segs0.length = 2 := by omega
      rcases h12 with h1 | h2
      · have hne := h0.2.2.1; simp only [h1] at hne; exact hne rfl
      · have hne := h0.2.2.1; simp only [h2] at hne; exact hne rfl
    obtain ⟨rotK, hrotK_lt, hrotK_min⟩ := exists_min_index segs0 hpos0
    let segs := segs0.rotate rotK
    have hlen_rot : segs.length = segs0.length := List.length_rotate segs0 rotK
    have hperm_rot : segs.Perm segs0 := List.rotate_perm segs0 rotK
    refine ⟨segs, by omega, (hperm_rot.map Prod.fst).nodup_iff.mpr hbs0_nd, cycValid_rotate segs0 hcyc0 rotK, ?_, ?_, ?_⟩
    · have := (hperm_rot.map (fun x => 1 + x.2)).sum_eq; omega
    · omega
    · intro j hj hj0
      have h0_eq : (segs[0]'(by omega)).1 = (segs0[rotK]'hrotK_lt).1 := by
        simp [segs, List.getElem_rotate, Nat.mod_eq_of_lt hrotK_lt]
      have hj_eq : (segs[j]'hj).1 = (segs0[(j + rotK) % segs0.length]'(Nat.mod_lt _ hpos0)).1 := by
        simp [segs, List.getElem_rotate]
      have hle := hrotK_min ((j + rotK) % segs0.length) (Nat.mod_lt _ hpos0)
      have hne_val : (segs[0]'(by omega)).1 ≠ (segs[j]'hj).1 := by
        have hnd := (hperm_rot.map Prod.fst).nodup_iff.mpr hbs0_nd
        intro heq; have hinj := List.nodup_iff_injective_getElem.mp hnd
        have := congrArg Fin.val (hinj (a₁ := ⟨0, by simp; omega⟩) (a₂ := ⟨j, by simp; omega⟩) (by simpa using heq))
        exact hj0 this.symm
      have hne_nat : (segs[0]'(by omega)).1.val ≠ (segs[j]'hj).1.val := fun h => hne_val (Fin.ext h)
      rw [h0_eq, hj_eq] at hne_nat ⊢; omega

/-! ### 4.3a Crossing Lower-Bound Checker (`length ≥ 33` for all crossing cycles) -/

private def checkShortCyclesLB (target : ℕ) (start second : Fin 30) :
    ℕ → Fin 30 → Fin 30 → ℕ → List (Fin 30) → Bool
  | 0, prev, cur, acc, _ =>
    if baseAdj cur start && (prev != start) then
      decide (target ≤ acc + (1 + cornerMin prev cur start) + (1 + cornerMin cur start second))
    else true
  | rem + 1, prev, cur, acc, vis =>
    if target ≤ acc then true
    else
      let okClose :=
        if baseAdj cur start && (prev != start) then
          decide (target ≤ acc + (1 + cornerMin prev cur start) + (1 + cornerMin cur start second))
        else true
      let okStep (i : Fin 3) : Bool :=
        let nxt := baseRot cur i
        if start.val < nxt.val && !(vis.elem nxt) then
          checkShortCyclesLB target start second rem cur nxt (acc + (1 + cornerMin prev cur nxt)) (nxt :: vis)
        else true
      okClose && okStep 0 && okStep 1 && okStep 2

private lemma checkShortCyclesLB_sound (target : ℕ) (start second : Fin 30) :
    ∀ (rest : List (Fin 30 × ℕ)) (rem : ℕ) (prev cur : Fin 30) (lCur lStart acc : ℕ) (vis : List (Fin 30)),
      rest.length ≤ rem → start.val < cur.val → (rest = [] → prev ≠ start) →
      (rest.map Prod.fst).Nodup → (∀ x ∈ rest, start.val < x.1.val ∧ x.1 ∉ vis) →
      (∀ i : ℕ, (hi : i < rest.length) → (let b := if _h0 : i = 0 then cur else (rest[i - 1]'(by omega)).1; baseAdj b (rest[i]'hi).1 = true)) →
      (let lastB := if _h0 : rest.length = 0 then cur else (rest[rest.length - 1]'(by omega)).1; baseAdj lastB start = true) →
      (let nxt0 := if _h0 : rest.length = 0 then start else (rest[0]'(by omega)).1; cornerMin prev cur nxt0 ≤ lCur) →
      (let lastB := if _h0 : rest.length = 0 then cur else (rest[rest.length - 1]'(by omega)).1; cornerMin lastB start second ≤ lStart) →
      (∀ i : ℕ, (hi : i < rest.length) → (let a := if _h0 : i = 0 then cur else (rest[i - 1]'(by omega)).1; let c := if h1 : i + 1 < rest.length then (rest[i + 1]'h1).1 else start; cornerMin a (rest[i]'hi).1 c ≤ (rest[i]'hi).2)) →
      checkShortCyclesLB target start second rem prev cur acc vis = true →
      target ≤ acc + (1 + lCur) + (rest.map (fun x => 1 + x.2)).sum + (1 + lStart) := by
  intro rest; induction rest with
  | nil =>
    intro rem prev cur lCur lStart acc vis _ _ hprev _ _ _ hclose hlCur hlStart _ hchk
    have hne : prev ≠ start := hprev rfl
    have hclose' : baseAdj cur start = true := by simpa using hclose
    have hlCur' : cornerMin prev cur start ≤ lCur := by simpa using hlCur
    have hlStart' : cornerMin cur start second ≤ lStart := by simpa using hlStart
    have hbn : (prev != start) = true := by simp [hne]
    cases rem with
    | zero =>
      simp only [checkShortCyclesLB, hclose', hbn, Bool.and_self, ↓reduceIte, decide_eq_true_eq] at hchk
      simp; omega
    | succ rem' =>
      by_cases hacc : target ≤ acc
      · omega
      · simp only [checkShortCyclesLB, hacc, ↓reduceIte] at hchk
        rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hchk
        have hc := hchk.1.1.1; simp only [hclose', hbn, Bool.and_self, ↓reduceIte, decide_eq_true_eq] at hc
        simp; omega
  | cons x tl ih =>
    rcases x with ⟨bx, lx⟩
    intro rem prev cur lCur lStart acc vis hle hcur_gt _ hnd hgt hadj hclose hlCur hlStart hlRest hchk
    cases rem with
    | zero => simp at hle
    | succ rem' =>
      by_cases hacc : target ≤ acc
      · omega
      · simp only [checkShortCyclesLB, hacc, ↓reduceIte] at hchk
        rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hchk
        have hstep0 : baseAdj cur bx = true := by have h := hadj 0 (by simp); exact h
        rcases (baseAdj_eq_true_iff cur bx).mp hstep0 with ⟨ix, hix⟩
        have hok : (if start.val < (baseRot cur ix).val && !(vis.elem (baseRot cur ix)) then checkShortCyclesLB target start second rem' cur (baseRot cur ix) (acc + (1 + cornerMin prev cur (baseRot cur ix))) (baseRot cur ix :: vis) else true) = true := by
          match ix with
          | ⟨0, _⟩ => exact hchk.1.1.2
          | ⟨1, _⟩ => exact hchk.1.2
          | ⟨2, _⟩ => exact hchk.2
        rw [hix] at hok
        have hbx_gt := hgt (bx, lx) (by simp)
        have helem : vis.elem bx = false := by
          cases he : vis.elem bx with
          | false => rfl
          | true => exact absurd (List.elem_iff.mp he) hbx_gt.2
        simp only [hbx_gt.1, decide_true, helem, Bool.not_false, Bool.and_self, ↓reduceIte] at hok
        have hnd_tl : (tl.map Prod.fst).Nodup := (List.nodup_cons.mp hnd).2
        have hbx_not_tl : bx ∉ tl.map Prod.fst := (List.nodup_cons.mp hnd).1
        have hgt_tl : ∀ y ∈ tl, start.val < y.1.val ∧ y.1 ∉ (bx :: vis) := by
          intro y hy; have h1 := hgt y (by simp [hy])
          refine ⟨h1.1, ?_⟩; simp only [List.mem_cons, not_or]
          exact ⟨fun he => hbx_not_tl (he ▸ List.mem_map_of_mem hy), h1.2⟩
        have hadj_tl : ∀ i : ℕ, (hi : i < tl.length) → (let b := if h0 : i = 0 then bx else (tl[i - 1]'(by omega)).1; baseAdj b (tl[i]'hi).1 = true) := by
          intro i hi; have h1 := hadj (i + 1) (by simpa using hi)
          cases i with
          | zero => simpa using h1
          | succ m => simpa using h1
        have hclose_tl : (let lastB := if h0 : tl.length = 0 then bx else (tl[tl.length - 1]'(by omega)).1; baseAdj lastB start = true) := by
          cases tl with
          | nil => simpa using hclose
          | cons _ _ => simpa using hclose
        have hlx : (let nxt0 := if h0 : tl.length = 0 then start else (tl[0]'(by omega)).1; cornerMin cur bx nxt0 ≤ lx) := by
          have h1 := hlRest 0 (by simp); cases tl with
          | nil => simpa using h1
          | cons _ _ => simpa using h1
        have hlStart_tl : (let lastB := if h0 : tl.length = 0 then bx else (tl[tl.length - 1]'(by omega)).1; cornerMin lastB start second ≤ lStart) := by
          cases tl with
          | nil => simpa using hlStart
          | cons _ _ => simpa using hlStart
        have hlRest_tl : ∀ i : ℕ, (hi : i < tl.length) → (let a := if h0 : i = 0 then bx else (tl[i - 1]'(by omega)).1; let c := if h1 : i + 1 < tl.length then (tl[i + 1]'h1).1 else start; cornerMin a (tl[i]'hi).1 c ≤ (tl[i]'hi).2) := by
          intro i hi; have h1 := hlRest (i + 1) (by simpa using hi)
          by_cases hn : i + 1 < tl.length
          · have hn' : i + 1 + 1 < ((bx, lx) :: tl).length := by simp; omega
            dsimp only at h1 ⊢; rw [dif_pos hn'] at h1; rw [dif_pos hn]
            cases i with
            | zero => simpa using h1
            | succ m => simpa using h1
          · have hn' : ¬ (i + 1 + 1 < ((bx, lx) :: tl).length) := by simp; omega
            dsimp only at h1 ⊢; rw [dif_neg hn'] at h1; rw [dif_neg hn]
            cases i with
            | zero => simpa using h1
            | succ m => simpa using h1
        have hrec := ih rem' cur bx lx lStart (acc + (1 + cornerMin prev cur bx)) (bx :: vis) (by simp at hle; omega) hbx_gt.1 (fun _ he => by rw [he] at hcur_gt; omega) hnd_tl hgt_tl hadj_tl hclose_tl hlx hlStart_tl hlRest_tl hok
        have hlCur' : cornerMin prev cur bx ≤ lCur := by simpa using hlCur
        simp only [List.map_cons, List.sum_cons] at hrec ⊢; omega

set_option maxHeartbeats 800000 in
private lemma short_cycles_lb_chunk0 : ∀ (start : Fin 30) (i : Fin 3), 0 ≤ start.val → start.val < 3 → start.val < (baseRot start i).val → checkShortCyclesLB 33 start (baseRot start i) 8 start (baseRot start i) 0 [baseRot start i, start] = true := by decide

set_option maxHeartbeats 800000 in
private lemma short_cycles_lb_chunk1 : ∀ (start : Fin 30) (i : Fin 3), 3 ≤ start.val → start.val < 6 → start.val < (baseRot start i).val → checkShortCyclesLB 33 start (baseRot start i) 8 start (baseRot start i) 0 [baseRot start i, start] = true := by decide

set_option maxHeartbeats 800000 in
private lemma short_cycles_lb_chunk2 : ∀ (start : Fin 30) (i : Fin 3), 6 ≤ start.val → start.val < 9 → start.val < (baseRot start i).val → checkShortCyclesLB 33 start (baseRot start i) 8 start (baseRot start i) 0 [baseRot start i, start] = true := by decide

set_option maxHeartbeats 800000 in
private lemma short_cycles_lb_chunk3 : ∀ (start : Fin 30) (i : Fin 3), 9 ≤ start.val → start.val < 12 → start.val < (baseRot start i).val → checkShortCyclesLB 33 start (baseRot start i) 8 start (baseRot start i) 0 [baseRot start i, start] = true := by decide

set_option maxHeartbeats 800000 in
private lemma short_cycles_lb_chunk4 : ∀ (start : Fin 30) (i : Fin 3), 12 ≤ start.val → start.val < 15 → start.val < (baseRot start i).val → checkShortCyclesLB 33 start (baseRot start i) 8 start (baseRot start i) 0 [baseRot start i, start] = true := by decide

set_option maxHeartbeats 800000 in
private lemma short_cycles_lb_chunk5 : ∀ (start : Fin 30) (i : Fin 3), 15 ≤ start.val → start.val < 18 → start.val < (baseRot start i).val → checkShortCyclesLB 33 start (baseRot start i) 8 start (baseRot start i) 0 [baseRot start i, start] = true := by decide

set_option maxHeartbeats 800000 in
private lemma short_cycles_lb_chunk6 : ∀ (start : Fin 30) (i : Fin 3), 18 ≤ start.val → start.val < 21 → start.val < (baseRot start i).val → checkShortCyclesLB 33 start (baseRot start i) 8 start (baseRot start i) 0 [baseRot start i, start] = true := by decide

set_option maxHeartbeats 800000 in
private lemma short_cycles_lb_chunk7 : ∀ (start : Fin 30) (i : Fin 3), 21 ≤ start.val → start.val < 24 → start.val < (baseRot start i).val → checkShortCyclesLB 33 start (baseRot start i) 8 start (baseRot start i) 0 [baseRot start i, start] = true := by decide

set_option maxHeartbeats 800000 in
private lemma short_cycles_lb_chunk8 : ∀ (start : Fin 30) (i : Fin 3), 24 ≤ start.val → start.val < 27 → start.val < (baseRot start i).val → checkShortCyclesLB 33 start (baseRot start i) 8 start (baseRot start i) 0 [baseRot start i, start] = true := by decide

set_option maxHeartbeats 800000 in
private lemma short_cycles_lb_chunk9 : ∀ (start : Fin 30) (i : Fin 3), 27 ≤ start.val → start.val < 30 → start.val < (baseRot start i).val → checkShortCyclesLB 33 start (baseRot start i) 8 start (baseRot start i) 0 [baseRot start i, start] = true := by decide

private lemma short_cycles_lb_verified : ∀ (start : Fin 30) (i : Fin 3), start.val < (baseRot start i).val → checkShortCyclesLB 33 start (baseRot start i) 8 start (baseRot start i) 0 [baseRot start i, start] = true := by
  intro start i hlt
  if h0 : start.val < 3 then exact short_cycles_lb_chunk0 start i (by omega) h0 hlt else
  if h1 : start.val < 6 then exact short_cycles_lb_chunk1 start i (by omega) h1 hlt else
  if h2 : start.val < 9 then exact short_cycles_lb_chunk2 start i (by omega) h2 hlt else
  if h3 : start.val < 12 then exact short_cycles_lb_chunk3 start i (by omega) h3 hlt else
  if h4 : start.val < 15 then exact short_cycles_lb_chunk4 start i (by omega) h4 hlt else
  if h5 : start.val < 18 then exact short_cycles_lb_chunk5 start i (by omega) h5 hlt else
  if h6 : start.val < 21 then exact short_cycles_lb_chunk6 start i (by omega) h6 hlt else
  if h7 : start.val < 24 then exact short_cycles_lb_chunk7 start i (by omega) h7 hlt else
  if h8 : start.val < 27 then exact short_cycles_lb_chunk8 start i (by omega) h8 hlt else
  exact short_cycles_lb_chunk9 start i (by omega) start.isLt hlt

theorem deVallibusF5_370_crossing_cycle_ge_33 {u : Fin 370} (p : deVallibusF5_370.Walk u u) (hp : p.IsCycle)
    (hcross : ∃ w ∈ p.support, block w ≠ block u) : 33 ≤ p.length := by
  obtain ⟨segs, hlen3, hnd, hcyc, hsum, hmin, hlt_min⟩ := crossing_cycle_canonical_segs p hp hcross
  by_cases hbig : 10 < segs.length
  · omega
  · rcases hcyc with ⟨hpos, hstep⟩
    match segs with
    | [] | [_] | [_, _] => simp at hlen3
    | (b0, l0) :: (b1, l1) :: rest =>
      have hrest_ne : rest ≠ [] := by intro hr; subst hr; simp at hlen3
      have hlen_eq : ((b0, l0) :: (b1, l1) :: rest).length = rest.length + 2 := rfl
      have hrest_le : rest.length ≤ 8 := by omega
      have hb0_b1 : baseAdj b0 b1 = true := by have h0 := hstep 0 (by omega); simpa using h0.2.1
      rcases (baseAdj_eq_true_iff b0 b1).mp hb0_b1 with ⟨i1, hi1⟩
      have hb1_gt : b0.val < b1.val := hlt_min 1 (by omega) (by decide)
      have hchk := short_cycles_lb_verified b0 i1 (hi1.symm ▸ hb1_gt); rw [hi1] at hchk
      have hnd_rest : (rest.map Prod.fst).Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2
      have hgt_rest : ∀ x ∈ rest, b0.val < x.1.val ∧ x.1 ∉ [b1, b0] := by
        intro x hx; obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hx
        have h1' : b0.val < (rest[idx]'hidx).1.val := hlt_min (idx + 2) (by omega) (by omega)
        have hb0_not := (List.nodup_cons.mp hnd).1
        have hb1_not := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
        refine ⟨h1', ?_⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨fun he => hb1_not (List.mem_map.mpr ⟨rest[idx]'hidx, List.getElem_mem hidx, he⟩), fun he => hb0_not (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨rest[idx]'hidx, List.getElem_mem hidx, he⟩))⟩
      have hadj_rest : ∀ i : ℕ, (hi : i < rest.length) → (let b := if _h0 : i = 0 then b1 else (rest[i - 1]'(by omega)).1; baseAdj b (rest[i]'hi).1 = true) := by
        intro i hi; have h := hstep (i + 1) (by omega)
        have hmod : (i + 1 + 1) % (rest.length + 2) = i + 2 := Nat.mod_eq_of_lt (by omega)
        have hc := h.2.1; simp only [hlen_eq, hmod] at hc
        cases i with
        | zero => exact hc
        | succ m => exact hc
      have hclose_rest : (let lastB := if _h0 : rest.length = 0 then b1 else (rest[rest.length - 1]'(by omega)).1; baseAdj lastB b0 = true) := by
        have hpos_r : 0 < rest.length := List.length_pos_of_ne_nil hrest_ne
        have h := hstep (rest.length + 1) (by omega)
        have hmod : (rest.length + 1 + 1) % (rest.length + 2) = 0 := Nat.mod_self _
        have hc := h.2.1; simp only [hlen_eq, hmod] at hc
        dsimp only; rw [dif_neg (by omega)]
        have hget : (((b0, l0) :: (b1, l1) :: rest)[rest.length + 1]'(by omega)).1 = (rest[rest.length - 1]'(by omega)).1 := by
          have hidx : rest.length + 1 = (rest.length - 1) + 2 := (by omega); simp [hidx]
        rw [hget] at hc; exact hc
      have hl1 : (let nxt0 := if _h0 : rest.length = 0 then b0 else (rest[0]'(by omega)).1; cornerMin b0 b1 nxt0 ≤ l1) := by
        have hpos_r : 0 < rest.length := List.length_pos_of_ne_nil hrest_ne
        have h := hstep 1 (by omega)
        have ha : (1 + (rest.length + 2) - 1) % (rest.length + 2) = 0 := by rw [Nat.add_sub_cancel_left, Nat.mod_self]
        have hc : (1 + 1) % (rest.length + 2) = 2 := Nat.mod_eq_of_lt (by omega)
        have hm := h.2.2.2; simp only [hlen_eq, ha, hc] at hm
        dsimp only; rw [dif_neg (by omega)]; exact hm
      have hl0 : (let lastB := if _h0 : rest.length = 0 then b1 else (rest[rest.length - 1]'(by omega)).1; cornerMin lastB b0 b1 ≤ l0) := by
        have hpos_r : 0 < rest.length := List.length_pos_of_ne_nil hrest_ne
        have h := hstep 0 (by omega)
        have ha : (0 + (rest.length + 2) - 1) % (rest.length + 2) = rest.length + 1 := by simp only [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
        have hc : (0 + 1) % (rest.length + 2) = 1 := Nat.mod_eq_of_lt (by omega)
        have hm := h.2.2.2; simp only [hlen_eq, ha, hc] at hm
        dsimp only; rw [dif_neg (by omega)]
        have hget : (((b0, l0) :: (b1, l1) :: rest)[rest.length + 1]'(by omega)).1 = (rest[rest.length - 1]'(by omega)).1 := by
          have hidx : rest.length + 1 = (rest.length - 1) + 2 := (by omega); simp [hidx]
        rw [hget] at hm; exact hm
      have hlRest : ∀ i : ℕ, (hi : i < rest.length) → (let a := if _h0 : i = 0 then b1 else (rest[i - 1]'(by omega)).1; let c := if h1 : i + 1 < rest.length then (rest[i + 1]'h1).1 else b0; cornerMin a (rest[i]'hi).1 c ≤ (rest[i]'hi).2) := by
        intro i hi; have h := hstep (i + 2) (by omega)
        have hm := h.2.2.2; simp only [hlen_eq] at hm
        have ha : (i + 2 + (rest.length + 2) - 1) % (rest.length + 2) = i + 1 := by
          have hadd : i + 2 + (rest.length + 2) - 1 = (i + 1) + (rest.length + 2) := (by omega)
          rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        simp only [ha] at hm
        by_cases hnext : i + 1 < rest.length
        · have hc : (i + 2 + 1) % (rest.length + 2) = i + 3 := Nat.mod_eq_of_lt (by omega)
          simp only [hc] at hm; dsimp only; rw [dif_pos hnext]
          cases i with
          | zero => exact hm
          | succ m => exact hm
        · have hc : (i + 2 + 1) % (rest.length + 2) = 0 := by have hteq : i + 2 + 1 = rest.length + 2 := (by omega); rw [hteq, Nat.mod_self]
          simp only [hc] at hm; dsimp only; rw [dif_neg hnext]
          cases i with
          | zero => exact hm
          | succ m => exact hm
      have hge := checkShortCyclesLB_sound 33 b0 b1 rest 8 b0 b1 l1 l0 0 [b1, b0] hrest_le hb1_gt (fun hr => absurd hr hrest_ne) hnd_rest hgt_rest hadj_rest hclose_rest hl1 hl0 hlRest hchk
      simp only [List.map_cons, List.sum_cons] at hsum; omega

/-! ### 4.4 Universal Intra-Block Cycle Absence & Final `no_C_k` Theorems -/

private lemma intra_block_cycle_len_le_card {u : Fin 370} (p : deVallibusF5_370.Walk u u) (hp : p.IsCycle)
    (hstay : ∀ z ∈ p.support, block z = block u) : p.length ≤ blockCard (block u) := by
  have hsub : p.support.tail.toFinset ⊆ Finset.univ.filter (fun v : Fin 370 => block v = block u) := by
    intro z hz; rw [List.mem_toFinset] at hz; rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ z, hstay z (List.mem_of_mem_tail hz)⟩
  have hle := Finset.card_le_card hsub
  have heq := List.toFinset_card_of_nodup hp.support_nodup
  have htail : p.support.tail.length = p.length := by simp [Walk.length_support]
  have hbc := block_card_eq (block u)
  omega

def blockStart (b : Fin 30) : ℕ :=
  if b.val < 15 then
    if b.val < 7 then
      if b.val < 3 then
        if b.val < 1 then
          0
        else
          if b.val < 2 then 15 else 22
      else
        if b.val < 5 then
          if b.val < 4 then 37 else 52
        else
          if b.val < 6 then 59 else 74
    else
      if b.val < 11 then
        if b.val < 9 then
          if b.val < 8 then 89 else 96
        else
          if b.val < 10 then 111 else 126
      else
        if b.val < 13 then
          if b.val < 12 then 133 else 148
        else
          if b.val < 14 then 163 else 170
  else
    if b.val < 22 then
      if b.val < 18 then
        if b.val < 16 then
          185
        else
          if b.val < 17 then 200 else 207
      else
        if b.val < 20 then
          if b.val < 19 then 222 else 237
        else
          if b.val < 21 then 244 else 259
    else
      if b.val < 26 then
        if b.val < 24 then
          if b.val < 23 then 274 else 281
        else
          if b.val < 25 then 296 else 311
      else
        if b.val < 28 then
          if b.val < 27 then 318 else 333
        else
          if b.val < 29 then 348 else 355

private lemma blockCard_le_max : ∀ b : Fin 30, blockCard b ≤ 15 := by decide

def intraDist (target u : Fin 370) : ℕ :=
  match target with
  | ⟨0, _⟩ => if 0 ≤ u.val ∧ u.val < 15 then (if u.val < 7 then (if u.val < 3 then (if u.val < 1 then 0 else (if u.val < 2 then 3 else 1)) else (if u.val < 5 then (if u.val < 4 then 2 else 2) else (if u.val < 6 then 4 else 4))) else (if u.val < 11 then (if u.val < 9 then (if u.val < 8 then 3 else 3) else (if u.val < 10 then 1 else 2)) else (if u.val < 13 then (if u.val < 12 then 2 else 4) else (if u.val < 14 then 4 else 3)))) else 17
  | ⟨1, _⟩ => if 1 ≤ u.val ∧ u.val < 15 then (if u.val < 8 then (if u.val < 4 then (if u.val < 2 then 0 else (if u.val < 3 then 2 else 1)) else (if u.val < 6 then (if u.val < 5 then 2 else 2) else (if u.val < 7 then 1 else 2))) else (if u.val < 11 then (if u.val < 9 then 5 else (if u.val < 10 then 6 else 6)) else (if u.val < 13 then (if u.val < 12 then 5 else 3) else (if u.val < 14 then 4 else 4)))) else 17
  | ⟨2, _⟩ => if 2 ≤ u.val ∧ u.val < 15 then (if u.val < 8 then (if u.val < 5 then (if u.val < 3 then 0 else (if u.val < 4 then 1 else 1)) else (if u.val < 6 then 3 else (if u.val < 7 then 3 else 2))) else (if u.val < 11 then (if u.val < 9 then 6 else (if u.val < 10 then 7 else 7)) else (if u.val < 13 then (if u.val < 12 then 6 else 4) else (if u.val < 14 then 5 else 5)))) else 17
  | ⟨3, _⟩ => if 3 ≤ u.val ∧ u.val < 15 then (if u.val < 9 then (if u.val < 6 then (if u.val < 4 then 0 else (if u.val < 5 then 1 else 3)) else (if u.val < 7 then 3 else (if u.val < 8 then 2 else 6))) else (if u.val < 12 then (if u.val < 10 then 7 else (if u.val < 11 then 7 else 6)) else (if u.val < 13 then 4 else (if u.val < 14 then 5 else 5)))) else 17
  | ⟨4, _⟩ => if 4 ≤ u.val ∧ u.val < 15 then (if u.val < 9 then (if u.val < 6 then (if u.val < 5 then 0 else 2) else (if u.val < 7 then 2 else (if u.val < 8 then 1 else 5))) else (if u.val < 12 then (if u.val < 10 then 6 else (if u.val < 11 then 6 else 5)) else (if u.val < 13 then 3 else (if u.val < 14 then 4 else 4)))) else 17
  | ⟨5, _⟩ => if 5 ≤ u.val ∧ u.val < 15 then (if u.val < 10 then (if u.val < 7 then (if u.val < 6 then 0 else 1) else (if u.val < 8 then 1 else (if u.val < 9 then 3 else 4))) else (if u.val < 12 then (if u.val < 11 then 4 else 3) else (if u.val < 13 then 1 else (if u.val < 14 then 2 else 2)))) else 17
  | ⟨6, _⟩ => if 6 ≤ u.val ∧ u.val < 15 then (if u.val < 10 then (if u.val < 8 then (if u.val < 7 then 0 else 1) else (if u.val < 9 then 17 else 17)) else (if u.val < 12 then (if u.val < 11 then 17 else 17) else (if u.val < 13 then 17 else (if u.val < 14 then 17 else 17)))) else 17
  | ⟨7, _⟩ => if 7 ≤ u.val ∧ u.val < 15 then (if u.val < 11 then (if u.val < 9 then (if u.val < 8 then 0 else 17) else (if u.val < 10 then 17 else 17)) else (if u.val < 13 then (if u.val < 12 then 17 else 17) else (if u.val < 14 then 17 else 17))) else 17
  | ⟨22, _⟩ => if 22 ≤ u.val ∧ u.val < 37 then (if u.val < 29 then (if u.val < 25 then (if u.val < 23 then 0 else (if u.val < 24 then 3 else 1)) else (if u.val < 27 then (if u.val < 26 then 2 else 2) else (if u.val < 28 then 4 else 4))) else (if u.val < 33 then (if u.val < 31 then (if u.val < 30 then 3 else 3) else (if u.val < 32 then 1 else 2)) else (if u.val < 35 then (if u.val < 34 then 2 else 4) else (if u.val < 36 then 4 else 3)))) else 17
  | ⟨23, _⟩ => if 23 ≤ u.val ∧ u.val < 37 then (if u.val < 30 then (if u.val < 26 then (if u.val < 24 then 0 else (if u.val < 25 then 2 else 1)) else (if u.val < 28 then (if u.val < 27 then 2 else 2) else (if u.val < 29 then 1 else 2))) else (if u.val < 33 then (if u.val < 31 then 5 else (if u.val < 32 then 6 else 6)) else (if u.val < 35 then (if u.val < 34 then 5 else 3) else (if u.val < 36 then 4 else 4)))) else 17
  | ⟨24, _⟩ => if 24 ≤ u.val ∧ u.val < 37 then (if u.val < 30 then (if u.val < 27 then (if u.val < 25 then 0 else (if u.val < 26 then 1 else 1)) else (if u.val < 28 then 3 else (if u.val < 29 then 3 else 2))) else (if u.val < 33 then (if u.val < 31 then 6 else (if u.val < 32 then 7 else 7)) else (if u.val < 35 then (if u.val < 34 then 6 else 4) else (if u.val < 36 then 5 else 5)))) else 17
  | ⟨25, _⟩ => if 25 ≤ u.val ∧ u.val < 37 then (if u.val < 31 then (if u.val < 28 then (if u.val < 26 then 0 else (if u.val < 27 then 1 else 3)) else (if u.val < 29 then 3 else (if u.val < 30 then 2 else 6))) else (if u.val < 34 then (if u.val < 32 then 7 else (if u.val < 33 then 7 else 6)) else (if u.val < 35 then 4 else (if u.val < 36 then 5 else 5)))) else 17
  | ⟨26, _⟩ => if 26 ≤ u.val ∧ u.val < 37 then (if u.val < 31 then (if u.val < 28 then (if u.val < 27 then 0 else 2) else (if u.val < 29 then 2 else (if u.val < 30 then 1 else 5))) else (if u.val < 34 then (if u.val < 32 then 6 else (if u.val < 33 then 6 else 5)) else (if u.val < 35 then 3 else (if u.val < 36 then 4 else 4)))) else 17
  | ⟨27, _⟩ => if 27 ≤ u.val ∧ u.val < 37 then (if u.val < 32 then (if u.val < 29 then (if u.val < 28 then 0 else 1) else (if u.val < 30 then 1 else (if u.val < 31 then 3 else 4))) else (if u.val < 34 then (if u.val < 33 then 4 else 3) else (if u.val < 35 then 1 else (if u.val < 36 then 2 else 2)))) else 17
  | ⟨28, _⟩ => if 28 ≤ u.val ∧ u.val < 37 then (if u.val < 32 then (if u.val < 30 then (if u.val < 29 then 0 else 1) else (if u.val < 31 then 17 else 17)) else (if u.val < 34 then (if u.val < 33 then 17 else 17) else (if u.val < 35 then 17 else (if u.val < 36 then 17 else 17)))) else 17
  | ⟨29, _⟩ => if 29 ≤ u.val ∧ u.val < 37 then (if u.val < 33 then (if u.val < 31 then (if u.val < 30 then 0 else 17) else (if u.val < 32 then 17 else 17)) else (if u.val < 35 then (if u.val < 34 then 17 else 17) else (if u.val < 36 then 17 else 17))) else 17
  | ⟨37, _⟩ => if 37 ≤ u.val ∧ u.val < 52 then (if u.val < 44 then (if u.val < 40 then (if u.val < 38 then 0 else (if u.val < 39 then 3 else 1)) else (if u.val < 42 then (if u.val < 41 then 2 else 2) else (if u.val < 43 then 4 else 4))) else (if u.val < 48 then (if u.val < 46 then (if u.val < 45 then 3 else 3) else (if u.val < 47 then 1 else 2)) else (if u.val < 50 then (if u.val < 49 then 2 else 4) else (if u.val < 51 then 4 else 3)))) else 17
  | ⟨38, _⟩ => if 38 ≤ u.val ∧ u.val < 52 then (if u.val < 45 then (if u.val < 41 then (if u.val < 39 then 0 else (if u.val < 40 then 2 else 1)) else (if u.val < 43 then (if u.val < 42 then 2 else 2) else (if u.val < 44 then 1 else 2))) else (if u.val < 48 then (if u.val < 46 then 5 else (if u.val < 47 then 6 else 6)) else (if u.val < 50 then (if u.val < 49 then 5 else 3) else (if u.val < 51 then 4 else 4)))) else 17
  | ⟨39, _⟩ => if 39 ≤ u.val ∧ u.val < 52 then (if u.val < 45 then (if u.val < 42 then (if u.val < 40 then 0 else (if u.val < 41 then 1 else 1)) else (if u.val < 43 then 3 else (if u.val < 44 then 3 else 2))) else (if u.val < 48 then (if u.val < 46 then 6 else (if u.val < 47 then 7 else 7)) else (if u.val < 50 then (if u.val < 49 then 6 else 4) else (if u.val < 51 then 5 else 5)))) else 17
  | ⟨40, _⟩ => if 40 ≤ u.val ∧ u.val < 52 then (if u.val < 46 then (if u.val < 43 then (if u.val < 41 then 0 else (if u.val < 42 then 1 else 3)) else (if u.val < 44 then 3 else (if u.val < 45 then 2 else 6))) else (if u.val < 49 then (if u.val < 47 then 7 else (if u.val < 48 then 7 else 6)) else (if u.val < 50 then 4 else (if u.val < 51 then 5 else 5)))) else 17
  | ⟨41, _⟩ => if 41 ≤ u.val ∧ u.val < 52 then (if u.val < 46 then (if u.val < 43 then (if u.val < 42 then 0 else 2) else (if u.val < 44 then 2 else (if u.val < 45 then 1 else 5))) else (if u.val < 49 then (if u.val < 47 then 6 else (if u.val < 48 then 6 else 5)) else (if u.val < 50 then 3 else (if u.val < 51 then 4 else 4)))) else 17
  | ⟨42, _⟩ => if 42 ≤ u.val ∧ u.val < 52 then (if u.val < 47 then (if u.val < 44 then (if u.val < 43 then 0 else 1) else (if u.val < 45 then 1 else (if u.val < 46 then 3 else 4))) else (if u.val < 49 then (if u.val < 48 then 4 else 3) else (if u.val < 50 then 1 else (if u.val < 51 then 2 else 2)))) else 17
  | ⟨43, _⟩ => if 43 ≤ u.val ∧ u.val < 52 then (if u.val < 47 then (if u.val < 45 then (if u.val < 44 then 0 else 1) else (if u.val < 46 then 17 else 17)) else (if u.val < 49 then (if u.val < 48 then 17 else 17) else (if u.val < 50 then 17 else (if u.val < 51 then 17 else 17)))) else 17
  | ⟨44, _⟩ => if 44 ≤ u.val ∧ u.val < 52 then (if u.val < 48 then (if u.val < 46 then (if u.val < 45 then 0 else 17) else (if u.val < 47 then 17 else 17)) else (if u.val < 50 then (if u.val < 49 then 17 else 17) else (if u.val < 51 then 17 else 17))) else 17
  | ⟨59, _⟩ => if 59 ≤ u.val ∧ u.val < 74 then (if u.val < 66 then (if u.val < 62 then (if u.val < 60 then 0 else (if u.val < 61 then 3 else 1)) else (if u.val < 64 then (if u.val < 63 then 2 else 2) else (if u.val < 65 then 4 else 4))) else (if u.val < 70 then (if u.val < 68 then (if u.val < 67 then 3 else 3) else (if u.val < 69 then 1 else 2)) else (if u.val < 72 then (if u.val < 71 then 2 else 4) else (if u.val < 73 then 4 else 3)))) else 17
  | ⟨60, _⟩ => if 60 ≤ u.val ∧ u.val < 74 then (if u.val < 67 then (if u.val < 63 then (if u.val < 61 then 0 else (if u.val < 62 then 2 else 1)) else (if u.val < 65 then (if u.val < 64 then 2 else 2) else (if u.val < 66 then 1 else 2))) else (if u.val < 70 then (if u.val < 68 then 5 else (if u.val < 69 then 6 else 6)) else (if u.val < 72 then (if u.val < 71 then 5 else 3) else (if u.val < 73 then 4 else 4)))) else 17
  | ⟨61, _⟩ => if 61 ≤ u.val ∧ u.val < 74 then (if u.val < 67 then (if u.val < 64 then (if u.val < 62 then 0 else (if u.val < 63 then 1 else 1)) else (if u.val < 65 then 3 else (if u.val < 66 then 3 else 2))) else (if u.val < 70 then (if u.val < 68 then 6 else (if u.val < 69 then 7 else 7)) else (if u.val < 72 then (if u.val < 71 then 6 else 4) else (if u.val < 73 then 5 else 5)))) else 17
  | ⟨62, _⟩ => if 62 ≤ u.val ∧ u.val < 74 then (if u.val < 68 then (if u.val < 65 then (if u.val < 63 then 0 else (if u.val < 64 then 1 else 3)) else (if u.val < 66 then 3 else (if u.val < 67 then 2 else 6))) else (if u.val < 71 then (if u.val < 69 then 7 else (if u.val < 70 then 7 else 6)) else (if u.val < 72 then 4 else (if u.val < 73 then 5 else 5)))) else 17
  | ⟨63, _⟩ => if 63 ≤ u.val ∧ u.val < 74 then (if u.val < 68 then (if u.val < 65 then (if u.val < 64 then 0 else 2) else (if u.val < 66 then 2 else (if u.val < 67 then 1 else 5))) else (if u.val < 71 then (if u.val < 69 then 6 else (if u.val < 70 then 6 else 5)) else (if u.val < 72 then 3 else (if u.val < 73 then 4 else 4)))) else 17
  | ⟨64, _⟩ => if 64 ≤ u.val ∧ u.val < 74 then (if u.val < 69 then (if u.val < 66 then (if u.val < 65 then 0 else 1) else (if u.val < 67 then 1 else (if u.val < 68 then 3 else 4))) else (if u.val < 71 then (if u.val < 70 then 4 else 3) else (if u.val < 72 then 1 else (if u.val < 73 then 2 else 2)))) else 17
  | ⟨65, _⟩ => if 65 ≤ u.val ∧ u.val < 74 then (if u.val < 69 then (if u.val < 67 then (if u.val < 66 then 0 else 1) else (if u.val < 68 then 17 else 17)) else (if u.val < 71 then (if u.val < 70 then 17 else 17) else (if u.val < 72 then 17 else (if u.val < 73 then 17 else 17)))) else 17
  | ⟨66, _⟩ => if 66 ≤ u.val ∧ u.val < 74 then (if u.val < 70 then (if u.val < 68 then (if u.val < 67 then 0 else 17) else (if u.val < 69 then 17 else 17)) else (if u.val < 72 then (if u.val < 71 then 17 else 17) else (if u.val < 73 then 17 else 17))) else 17
  | ⟨74, _⟩ => if 74 ≤ u.val ∧ u.val < 89 then (if u.val < 81 then (if u.val < 77 then (if u.val < 75 then 0 else (if u.val < 76 then 3 else 1)) else (if u.val < 79 then (if u.val < 78 then 2 else 2) else (if u.val < 80 then 4 else 4))) else (if u.val < 85 then (if u.val < 83 then (if u.val < 82 then 3 else 3) else (if u.val < 84 then 1 else 2)) else (if u.val < 87 then (if u.val < 86 then 2 else 4) else (if u.val < 88 then 4 else 3)))) else 17
  | ⟨75, _⟩ => if 75 ≤ u.val ∧ u.val < 89 then (if u.val < 82 then (if u.val < 78 then (if u.val < 76 then 0 else (if u.val < 77 then 2 else 1)) else (if u.val < 80 then (if u.val < 79 then 2 else 2) else (if u.val < 81 then 1 else 2))) else (if u.val < 85 then (if u.val < 83 then 5 else (if u.val < 84 then 6 else 6)) else (if u.val < 87 then (if u.val < 86 then 5 else 3) else (if u.val < 88 then 4 else 4)))) else 17
  | ⟨76, _⟩ => if 76 ≤ u.val ∧ u.val < 89 then (if u.val < 82 then (if u.val < 79 then (if u.val < 77 then 0 else (if u.val < 78 then 1 else 1)) else (if u.val < 80 then 3 else (if u.val < 81 then 3 else 2))) else (if u.val < 85 then (if u.val < 83 then 6 else (if u.val < 84 then 7 else 7)) else (if u.val < 87 then (if u.val < 86 then 6 else 4) else (if u.val < 88 then 5 else 5)))) else 17
  | ⟨77, _⟩ => if 77 ≤ u.val ∧ u.val < 89 then (if u.val < 83 then (if u.val < 80 then (if u.val < 78 then 0 else (if u.val < 79 then 1 else 3)) else (if u.val < 81 then 3 else (if u.val < 82 then 2 else 6))) else (if u.val < 86 then (if u.val < 84 then 7 else (if u.val < 85 then 7 else 6)) else (if u.val < 87 then 4 else (if u.val < 88 then 5 else 5)))) else 17
  | ⟨78, _⟩ => if 78 ≤ u.val ∧ u.val < 89 then (if u.val < 83 then (if u.val < 80 then (if u.val < 79 then 0 else 2) else (if u.val < 81 then 2 else (if u.val < 82 then 1 else 5))) else (if u.val < 86 then (if u.val < 84 then 6 else (if u.val < 85 then 6 else 5)) else (if u.val < 87 then 3 else (if u.val < 88 then 4 else 4)))) else 17
  | ⟨79, _⟩ => if 79 ≤ u.val ∧ u.val < 89 then (if u.val < 84 then (if u.val < 81 then (if u.val < 80 then 0 else 1) else (if u.val < 82 then 1 else (if u.val < 83 then 3 else 4))) else (if u.val < 86 then (if u.val < 85 then 4 else 3) else (if u.val < 87 then 1 else (if u.val < 88 then 2 else 2)))) else 17
  | ⟨80, _⟩ => if 80 ≤ u.val ∧ u.val < 89 then (if u.val < 84 then (if u.val < 82 then (if u.val < 81 then 0 else 1) else (if u.val < 83 then 17 else 17)) else (if u.val < 86 then (if u.val < 85 then 17 else 17) else (if u.val < 87 then 17 else (if u.val < 88 then 17 else 17)))) else 17
  | ⟨81, _⟩ => if 81 ≤ u.val ∧ u.val < 89 then (if u.val < 85 then (if u.val < 83 then (if u.val < 82 then 0 else 17) else (if u.val < 84 then 17 else 17)) else (if u.val < 87 then (if u.val < 86 then 17 else 17) else (if u.val < 88 then 17 else 17))) else 17
  | ⟨96, _⟩ => if 96 ≤ u.val ∧ u.val < 111 then (if u.val < 103 then (if u.val < 99 then (if u.val < 97 then 0 else (if u.val < 98 then 3 else 1)) else (if u.val < 101 then (if u.val < 100 then 2 else 2) else (if u.val < 102 then 4 else 4))) else (if u.val < 107 then (if u.val < 105 then (if u.val < 104 then 3 else 3) else (if u.val < 106 then 1 else 2)) else (if u.val < 109 then (if u.val < 108 then 2 else 4) else (if u.val < 110 then 4 else 3)))) else 17
  | ⟨97, _⟩ => if 97 ≤ u.val ∧ u.val < 111 then (if u.val < 104 then (if u.val < 100 then (if u.val < 98 then 0 else (if u.val < 99 then 2 else 1)) else (if u.val < 102 then (if u.val < 101 then 2 else 2) else (if u.val < 103 then 1 else 2))) else (if u.val < 107 then (if u.val < 105 then 5 else (if u.val < 106 then 6 else 6)) else (if u.val < 109 then (if u.val < 108 then 5 else 3) else (if u.val < 110 then 4 else 4)))) else 17
  | ⟨98, _⟩ => if 98 ≤ u.val ∧ u.val < 111 then (if u.val < 104 then (if u.val < 101 then (if u.val < 99 then 0 else (if u.val < 100 then 1 else 1)) else (if u.val < 102 then 3 else (if u.val < 103 then 3 else 2))) else (if u.val < 107 then (if u.val < 105 then 6 else (if u.val < 106 then 7 else 7)) else (if u.val < 109 then (if u.val < 108 then 6 else 4) else (if u.val < 110 then 5 else 5)))) else 17
  | ⟨99, _⟩ => if 99 ≤ u.val ∧ u.val < 111 then (if u.val < 105 then (if u.val < 102 then (if u.val < 100 then 0 else (if u.val < 101 then 1 else 3)) else (if u.val < 103 then 3 else (if u.val < 104 then 2 else 6))) else (if u.val < 108 then (if u.val < 106 then 7 else (if u.val < 107 then 7 else 6)) else (if u.val < 109 then 4 else (if u.val < 110 then 5 else 5)))) else 17
  | ⟨100, _⟩ => if 100 ≤ u.val ∧ u.val < 111 then (if u.val < 105 then (if u.val < 102 then (if u.val < 101 then 0 else 2) else (if u.val < 103 then 2 else (if u.val < 104 then 1 else 5))) else (if u.val < 108 then (if u.val < 106 then 6 else (if u.val < 107 then 6 else 5)) else (if u.val < 109 then 3 else (if u.val < 110 then 4 else 4)))) else 17
  | ⟨101, _⟩ => if 101 ≤ u.val ∧ u.val < 111 then (if u.val < 106 then (if u.val < 103 then (if u.val < 102 then 0 else 1) else (if u.val < 104 then 1 else (if u.val < 105 then 3 else 4))) else (if u.val < 108 then (if u.val < 107 then 4 else 3) else (if u.val < 109 then 1 else (if u.val < 110 then 2 else 2)))) else 17
  | ⟨102, _⟩ => if 102 ≤ u.val ∧ u.val < 111 then (if u.val < 106 then (if u.val < 104 then (if u.val < 103 then 0 else 1) else (if u.val < 105 then 17 else 17)) else (if u.val < 108 then (if u.val < 107 then 17 else 17) else (if u.val < 109 then 17 else (if u.val < 110 then 17 else 17)))) else 17
  | ⟨103, _⟩ => if 103 ≤ u.val ∧ u.val < 111 then (if u.val < 107 then (if u.val < 105 then (if u.val < 104 then 0 else 17) else (if u.val < 106 then 17 else 17)) else (if u.val < 109 then (if u.val < 108 then 17 else 17) else (if u.val < 110 then 17 else 17))) else 17
  | ⟨111, _⟩ => if 111 ≤ u.val ∧ u.val < 126 then (if u.val < 118 then (if u.val < 114 then (if u.val < 112 then 0 else (if u.val < 113 then 3 else 1)) else (if u.val < 116 then (if u.val < 115 then 2 else 2) else (if u.val < 117 then 4 else 4))) else (if u.val < 122 then (if u.val < 120 then (if u.val < 119 then 3 else 3) else (if u.val < 121 then 1 else 2)) else (if u.val < 124 then (if u.val < 123 then 2 else 4) else (if u.val < 125 then 4 else 3)))) else 17
  | ⟨112, _⟩ => if 112 ≤ u.val ∧ u.val < 126 then (if u.val < 119 then (if u.val < 115 then (if u.val < 113 then 0 else (if u.val < 114 then 2 else 1)) else (if u.val < 117 then (if u.val < 116 then 2 else 2) else (if u.val < 118 then 1 else 2))) else (if u.val < 122 then (if u.val < 120 then 5 else (if u.val < 121 then 6 else 6)) else (if u.val < 124 then (if u.val < 123 then 5 else 3) else (if u.val < 125 then 4 else 4)))) else 17
  | ⟨113, _⟩ => if 113 ≤ u.val ∧ u.val < 126 then (if u.val < 119 then (if u.val < 116 then (if u.val < 114 then 0 else (if u.val < 115 then 1 else 1)) else (if u.val < 117 then 3 else (if u.val < 118 then 3 else 2))) else (if u.val < 122 then (if u.val < 120 then 6 else (if u.val < 121 then 7 else 7)) else (if u.val < 124 then (if u.val < 123 then 6 else 4) else (if u.val < 125 then 5 else 5)))) else 17
  | ⟨114, _⟩ => if 114 ≤ u.val ∧ u.val < 126 then (if u.val < 120 then (if u.val < 117 then (if u.val < 115 then 0 else (if u.val < 116 then 1 else 3)) else (if u.val < 118 then 3 else (if u.val < 119 then 2 else 6))) else (if u.val < 123 then (if u.val < 121 then 7 else (if u.val < 122 then 7 else 6)) else (if u.val < 124 then 4 else (if u.val < 125 then 5 else 5)))) else 17
  | ⟨115, _⟩ => if 115 ≤ u.val ∧ u.val < 126 then (if u.val < 120 then (if u.val < 117 then (if u.val < 116 then 0 else 2) else (if u.val < 118 then 2 else (if u.val < 119 then 1 else 5))) else (if u.val < 123 then (if u.val < 121 then 6 else (if u.val < 122 then 6 else 5)) else (if u.val < 124 then 3 else (if u.val < 125 then 4 else 4)))) else 17
  | ⟨116, _⟩ => if 116 ≤ u.val ∧ u.val < 126 then (if u.val < 121 then (if u.val < 118 then (if u.val < 117 then 0 else 1) else (if u.val < 119 then 1 else (if u.val < 120 then 3 else 4))) else (if u.val < 123 then (if u.val < 122 then 4 else 3) else (if u.val < 124 then 1 else (if u.val < 125 then 2 else 2)))) else 17
  | ⟨117, _⟩ => if 117 ≤ u.val ∧ u.val < 126 then (if u.val < 121 then (if u.val < 119 then (if u.val < 118 then 0 else 1) else (if u.val < 120 then 17 else 17)) else (if u.val < 123 then (if u.val < 122 then 17 else 17) else (if u.val < 124 then 17 else (if u.val < 125 then 17 else 17)))) else 17
  | ⟨118, _⟩ => if 118 ≤ u.val ∧ u.val < 126 then (if u.val < 122 then (if u.val < 120 then (if u.val < 119 then 0 else 17) else (if u.val < 121 then 17 else 17)) else (if u.val < 124 then (if u.val < 123 then 17 else 17) else (if u.val < 125 then 17 else 17))) else 17
  | ⟨133, _⟩ => if 133 ≤ u.val ∧ u.val < 148 then (if u.val < 140 then (if u.val < 136 then (if u.val < 134 then 0 else (if u.val < 135 then 3 else 1)) else (if u.val < 138 then (if u.val < 137 then 2 else 2) else (if u.val < 139 then 4 else 4))) else (if u.val < 144 then (if u.val < 142 then (if u.val < 141 then 3 else 3) else (if u.val < 143 then 1 else 2)) else (if u.val < 146 then (if u.val < 145 then 2 else 4) else (if u.val < 147 then 4 else 3)))) else 17
  | ⟨134, _⟩ => if 134 ≤ u.val ∧ u.val < 148 then (if u.val < 141 then (if u.val < 137 then (if u.val < 135 then 0 else (if u.val < 136 then 2 else 1)) else (if u.val < 139 then (if u.val < 138 then 2 else 2) else (if u.val < 140 then 1 else 2))) else (if u.val < 144 then (if u.val < 142 then 5 else (if u.val < 143 then 6 else 6)) else (if u.val < 146 then (if u.val < 145 then 5 else 3) else (if u.val < 147 then 4 else 4)))) else 17
  | ⟨135, _⟩ => if 135 ≤ u.val ∧ u.val < 148 then (if u.val < 141 then (if u.val < 138 then (if u.val < 136 then 0 else (if u.val < 137 then 1 else 1)) else (if u.val < 139 then 3 else (if u.val < 140 then 3 else 2))) else (if u.val < 144 then (if u.val < 142 then 6 else (if u.val < 143 then 7 else 7)) else (if u.val < 146 then (if u.val < 145 then 6 else 4) else (if u.val < 147 then 5 else 5)))) else 17
  | ⟨136, _⟩ => if 136 ≤ u.val ∧ u.val < 148 then (if u.val < 142 then (if u.val < 139 then (if u.val < 137 then 0 else (if u.val < 138 then 1 else 3)) else (if u.val < 140 then 3 else (if u.val < 141 then 2 else 6))) else (if u.val < 145 then (if u.val < 143 then 7 else (if u.val < 144 then 7 else 6)) else (if u.val < 146 then 4 else (if u.val < 147 then 5 else 5)))) else 17
  | ⟨137, _⟩ => if 137 ≤ u.val ∧ u.val < 148 then (if u.val < 142 then (if u.val < 139 then (if u.val < 138 then 0 else 2) else (if u.val < 140 then 2 else (if u.val < 141 then 1 else 5))) else (if u.val < 145 then (if u.val < 143 then 6 else (if u.val < 144 then 6 else 5)) else (if u.val < 146 then 3 else (if u.val < 147 then 4 else 4)))) else 17
  | ⟨138, _⟩ => if 138 ≤ u.val ∧ u.val < 148 then (if u.val < 143 then (if u.val < 140 then (if u.val < 139 then 0 else 1) else (if u.val < 141 then 1 else (if u.val < 142 then 3 else 4))) else (if u.val < 145 then (if u.val < 144 then 4 else 3) else (if u.val < 146 then 1 else (if u.val < 147 then 2 else 2)))) else 17
  | ⟨139, _⟩ => if 139 ≤ u.val ∧ u.val < 148 then (if u.val < 143 then (if u.val < 141 then (if u.val < 140 then 0 else 1) else (if u.val < 142 then 17 else 17)) else (if u.val < 145 then (if u.val < 144 then 17 else 17) else (if u.val < 146 then 17 else (if u.val < 147 then 17 else 17)))) else 17
  | ⟨140, _⟩ => if 140 ≤ u.val ∧ u.val < 148 then (if u.val < 144 then (if u.val < 142 then (if u.val < 141 then 0 else 17) else (if u.val < 143 then 17 else 17)) else (if u.val < 146 then (if u.val < 145 then 17 else 17) else (if u.val < 147 then 17 else 17))) else 17
  | ⟨148, _⟩ => if 148 ≤ u.val ∧ u.val < 163 then (if u.val < 155 then (if u.val < 151 then (if u.val < 149 then 0 else (if u.val < 150 then 3 else 1)) else (if u.val < 153 then (if u.val < 152 then 2 else 2) else (if u.val < 154 then 4 else 4))) else (if u.val < 159 then (if u.val < 157 then (if u.val < 156 then 3 else 3) else (if u.val < 158 then 1 else 2)) else (if u.val < 161 then (if u.val < 160 then 2 else 4) else (if u.val < 162 then 4 else 3)))) else 17
  | ⟨149, _⟩ => if 149 ≤ u.val ∧ u.val < 163 then (if u.val < 156 then (if u.val < 152 then (if u.val < 150 then 0 else (if u.val < 151 then 2 else 1)) else (if u.val < 154 then (if u.val < 153 then 2 else 2) else (if u.val < 155 then 1 else 2))) else (if u.val < 159 then (if u.val < 157 then 5 else (if u.val < 158 then 6 else 6)) else (if u.val < 161 then (if u.val < 160 then 5 else 3) else (if u.val < 162 then 4 else 4)))) else 17
  | ⟨150, _⟩ => if 150 ≤ u.val ∧ u.val < 163 then (if u.val < 156 then (if u.val < 153 then (if u.val < 151 then 0 else (if u.val < 152 then 1 else 1)) else (if u.val < 154 then 3 else (if u.val < 155 then 3 else 2))) else (if u.val < 159 then (if u.val < 157 then 6 else (if u.val < 158 then 7 else 7)) else (if u.val < 161 then (if u.val < 160 then 6 else 4) else (if u.val < 162 then 5 else 5)))) else 17
  | ⟨151, _⟩ => if 151 ≤ u.val ∧ u.val < 163 then (if u.val < 157 then (if u.val < 154 then (if u.val < 152 then 0 else (if u.val < 153 then 1 else 3)) else (if u.val < 155 then 3 else (if u.val < 156 then 2 else 6))) else (if u.val < 160 then (if u.val < 158 then 7 else (if u.val < 159 then 7 else 6)) else (if u.val < 161 then 4 else (if u.val < 162 then 5 else 5)))) else 17
  | ⟨152, _⟩ => if 152 ≤ u.val ∧ u.val < 163 then (if u.val < 157 then (if u.val < 154 then (if u.val < 153 then 0 else 2) else (if u.val < 155 then 2 else (if u.val < 156 then 1 else 5))) else (if u.val < 160 then (if u.val < 158 then 6 else (if u.val < 159 then 6 else 5)) else (if u.val < 161 then 3 else (if u.val < 162 then 4 else 4)))) else 17
  | ⟨153, _⟩ => if 153 ≤ u.val ∧ u.val < 163 then (if u.val < 158 then (if u.val < 155 then (if u.val < 154 then 0 else 1) else (if u.val < 156 then 1 else (if u.val < 157 then 3 else 4))) else (if u.val < 160 then (if u.val < 159 then 4 else 3) else (if u.val < 161 then 1 else (if u.val < 162 then 2 else 2)))) else 17
  | ⟨154, _⟩ => if 154 ≤ u.val ∧ u.val < 163 then (if u.val < 158 then (if u.val < 156 then (if u.val < 155 then 0 else 1) else (if u.val < 157 then 17 else 17)) else (if u.val < 160 then (if u.val < 159 then 17 else 17) else (if u.val < 161 then 17 else (if u.val < 162 then 17 else 17)))) else 17
  | ⟨155, _⟩ => if 155 ≤ u.val ∧ u.val < 163 then (if u.val < 159 then (if u.val < 157 then (if u.val < 156 then 0 else 17) else (if u.val < 158 then 17 else 17)) else (if u.val < 161 then (if u.val < 160 then 17 else 17) else (if u.val < 162 then 17 else 17))) else 17
  | ⟨170, _⟩ => if 170 ≤ u.val ∧ u.val < 185 then (if u.val < 177 then (if u.val < 173 then (if u.val < 171 then 0 else (if u.val < 172 then 3 else 1)) else (if u.val < 175 then (if u.val < 174 then 2 else 2) else (if u.val < 176 then 4 else 4))) else (if u.val < 181 then (if u.val < 179 then (if u.val < 178 then 3 else 3) else (if u.val < 180 then 1 else 2)) else (if u.val < 183 then (if u.val < 182 then 2 else 4) else (if u.val < 184 then 4 else 3)))) else 17
  | ⟨171, _⟩ => if 171 ≤ u.val ∧ u.val < 185 then (if u.val < 178 then (if u.val < 174 then (if u.val < 172 then 0 else (if u.val < 173 then 2 else 1)) else (if u.val < 176 then (if u.val < 175 then 2 else 2) else (if u.val < 177 then 1 else 2))) else (if u.val < 181 then (if u.val < 179 then 5 else (if u.val < 180 then 6 else 6)) else (if u.val < 183 then (if u.val < 182 then 5 else 3) else (if u.val < 184 then 4 else 4)))) else 17
  | ⟨172, _⟩ => if 172 ≤ u.val ∧ u.val < 185 then (if u.val < 178 then (if u.val < 175 then (if u.val < 173 then 0 else (if u.val < 174 then 1 else 1)) else (if u.val < 176 then 3 else (if u.val < 177 then 3 else 2))) else (if u.val < 181 then (if u.val < 179 then 6 else (if u.val < 180 then 7 else 7)) else (if u.val < 183 then (if u.val < 182 then 6 else 4) else (if u.val < 184 then 5 else 5)))) else 17
  | ⟨173, _⟩ => if 173 ≤ u.val ∧ u.val < 185 then (if u.val < 179 then (if u.val < 176 then (if u.val < 174 then 0 else (if u.val < 175 then 1 else 3)) else (if u.val < 177 then 3 else (if u.val < 178 then 2 else 6))) else (if u.val < 182 then (if u.val < 180 then 7 else (if u.val < 181 then 7 else 6)) else (if u.val < 183 then 4 else (if u.val < 184 then 5 else 5)))) else 17
  | ⟨174, _⟩ => if 174 ≤ u.val ∧ u.val < 185 then (if u.val < 179 then (if u.val < 176 then (if u.val < 175 then 0 else 2) else (if u.val < 177 then 2 else (if u.val < 178 then 1 else 5))) else (if u.val < 182 then (if u.val < 180 then 6 else (if u.val < 181 then 6 else 5)) else (if u.val < 183 then 3 else (if u.val < 184 then 4 else 4)))) else 17
  | ⟨175, _⟩ => if 175 ≤ u.val ∧ u.val < 185 then (if u.val < 180 then (if u.val < 177 then (if u.val < 176 then 0 else 1) else (if u.val < 178 then 1 else (if u.val < 179 then 3 else 4))) else (if u.val < 182 then (if u.val < 181 then 4 else 3) else (if u.val < 183 then 1 else (if u.val < 184 then 2 else 2)))) else 17
  | ⟨176, _⟩ => if 176 ≤ u.val ∧ u.val < 185 then (if u.val < 180 then (if u.val < 178 then (if u.val < 177 then 0 else 1) else (if u.val < 179 then 17 else 17)) else (if u.val < 182 then (if u.val < 181 then 17 else 17) else (if u.val < 183 then 17 else (if u.val < 184 then 17 else 17)))) else 17
  | ⟨177, _⟩ => if 177 ≤ u.val ∧ u.val < 185 then (if u.val < 181 then (if u.val < 179 then (if u.val < 178 then 0 else 17) else (if u.val < 180 then 17 else 17)) else (if u.val < 183 then (if u.val < 182 then 17 else 17) else (if u.val < 184 then 17 else 17))) else 17
  | ⟨185, _⟩ => if 185 ≤ u.val ∧ u.val < 200 then (if u.val < 192 then (if u.val < 188 then (if u.val < 186 then 0 else (if u.val < 187 then 3 else 1)) else (if u.val < 190 then (if u.val < 189 then 2 else 2) else (if u.val < 191 then 4 else 4))) else (if u.val < 196 then (if u.val < 194 then (if u.val < 193 then 3 else 3) else (if u.val < 195 then 1 else 2)) else (if u.val < 198 then (if u.val < 197 then 2 else 4) else (if u.val < 199 then 4 else 3)))) else 17
  | ⟨186, _⟩ => if 186 ≤ u.val ∧ u.val < 200 then (if u.val < 193 then (if u.val < 189 then (if u.val < 187 then 0 else (if u.val < 188 then 2 else 1)) else (if u.val < 191 then (if u.val < 190 then 2 else 2) else (if u.val < 192 then 1 else 2))) else (if u.val < 196 then (if u.val < 194 then 5 else (if u.val < 195 then 6 else 6)) else (if u.val < 198 then (if u.val < 197 then 5 else 3) else (if u.val < 199 then 4 else 4)))) else 17
  | ⟨187, _⟩ => if 187 ≤ u.val ∧ u.val < 200 then (if u.val < 193 then (if u.val < 190 then (if u.val < 188 then 0 else (if u.val < 189 then 1 else 1)) else (if u.val < 191 then 3 else (if u.val < 192 then 3 else 2))) else (if u.val < 196 then (if u.val < 194 then 6 else (if u.val < 195 then 7 else 7)) else (if u.val < 198 then (if u.val < 197 then 6 else 4) else (if u.val < 199 then 5 else 5)))) else 17
  | ⟨188, _⟩ => if 188 ≤ u.val ∧ u.val < 200 then (if u.val < 194 then (if u.val < 191 then (if u.val < 189 then 0 else (if u.val < 190 then 1 else 3)) else (if u.val < 192 then 3 else (if u.val < 193 then 2 else 6))) else (if u.val < 197 then (if u.val < 195 then 7 else (if u.val < 196 then 7 else 6)) else (if u.val < 198 then 4 else (if u.val < 199 then 5 else 5)))) else 17
  | ⟨189, _⟩ => if 189 ≤ u.val ∧ u.val < 200 then (if u.val < 194 then (if u.val < 191 then (if u.val < 190 then 0 else 2) else (if u.val < 192 then 2 else (if u.val < 193 then 1 else 5))) else (if u.val < 197 then (if u.val < 195 then 6 else (if u.val < 196 then 6 else 5)) else (if u.val < 198 then 3 else (if u.val < 199 then 4 else 4)))) else 17
  | ⟨190, _⟩ => if 190 ≤ u.val ∧ u.val < 200 then (if u.val < 195 then (if u.val < 192 then (if u.val < 191 then 0 else 1) else (if u.val < 193 then 1 else (if u.val < 194 then 3 else 4))) else (if u.val < 197 then (if u.val < 196 then 4 else 3) else (if u.val < 198 then 1 else (if u.val < 199 then 2 else 2)))) else 17
  | ⟨191, _⟩ => if 191 ≤ u.val ∧ u.val < 200 then (if u.val < 195 then (if u.val < 193 then (if u.val < 192 then 0 else 1) else (if u.val < 194 then 17 else 17)) else (if u.val < 197 then (if u.val < 196 then 17 else 17) else (if u.val < 198 then 17 else (if u.val < 199 then 17 else 17)))) else 17
  | ⟨192, _⟩ => if 192 ≤ u.val ∧ u.val < 200 then (if u.val < 196 then (if u.val < 194 then (if u.val < 193 then 0 else 17) else (if u.val < 195 then 17 else 17)) else (if u.val < 198 then (if u.val < 197 then 17 else 17) else (if u.val < 199 then 17 else 17))) else 17
  | ⟨207, _⟩ => if 207 ≤ u.val ∧ u.val < 222 then (if u.val < 214 then (if u.val < 210 then (if u.val < 208 then 0 else (if u.val < 209 then 3 else 1)) else (if u.val < 212 then (if u.val < 211 then 2 else 2) else (if u.val < 213 then 4 else 4))) else (if u.val < 218 then (if u.val < 216 then (if u.val < 215 then 3 else 3) else (if u.val < 217 then 1 else 2)) else (if u.val < 220 then (if u.val < 219 then 2 else 4) else (if u.val < 221 then 4 else 3)))) else 17
  | ⟨208, _⟩ => if 208 ≤ u.val ∧ u.val < 222 then (if u.val < 215 then (if u.val < 211 then (if u.val < 209 then 0 else (if u.val < 210 then 2 else 1)) else (if u.val < 213 then (if u.val < 212 then 2 else 2) else (if u.val < 214 then 1 else 2))) else (if u.val < 218 then (if u.val < 216 then 5 else (if u.val < 217 then 6 else 6)) else (if u.val < 220 then (if u.val < 219 then 5 else 3) else (if u.val < 221 then 4 else 4)))) else 17
  | ⟨209, _⟩ => if 209 ≤ u.val ∧ u.val < 222 then (if u.val < 215 then (if u.val < 212 then (if u.val < 210 then 0 else (if u.val < 211 then 1 else 1)) else (if u.val < 213 then 3 else (if u.val < 214 then 3 else 2))) else (if u.val < 218 then (if u.val < 216 then 6 else (if u.val < 217 then 7 else 7)) else (if u.val < 220 then (if u.val < 219 then 6 else 4) else (if u.val < 221 then 5 else 5)))) else 17
  | ⟨210, _⟩ => if 210 ≤ u.val ∧ u.val < 222 then (if u.val < 216 then (if u.val < 213 then (if u.val < 211 then 0 else (if u.val < 212 then 1 else 3)) else (if u.val < 214 then 3 else (if u.val < 215 then 2 else 6))) else (if u.val < 219 then (if u.val < 217 then 7 else (if u.val < 218 then 7 else 6)) else (if u.val < 220 then 4 else (if u.val < 221 then 5 else 5)))) else 17
  | ⟨211, _⟩ => if 211 ≤ u.val ∧ u.val < 222 then (if u.val < 216 then (if u.val < 213 then (if u.val < 212 then 0 else 2) else (if u.val < 214 then 2 else (if u.val < 215 then 1 else 5))) else (if u.val < 219 then (if u.val < 217 then 6 else (if u.val < 218 then 6 else 5)) else (if u.val < 220 then 3 else (if u.val < 221 then 4 else 4)))) else 17
  | ⟨212, _⟩ => if 212 ≤ u.val ∧ u.val < 222 then (if u.val < 217 then (if u.val < 214 then (if u.val < 213 then 0 else 1) else (if u.val < 215 then 1 else (if u.val < 216 then 3 else 4))) else (if u.val < 219 then (if u.val < 218 then 4 else 3) else (if u.val < 220 then 1 else (if u.val < 221 then 2 else 2)))) else 17
  | ⟨213, _⟩ => if 213 ≤ u.val ∧ u.val < 222 then (if u.val < 217 then (if u.val < 215 then (if u.val < 214 then 0 else 1) else (if u.val < 216 then 17 else 17)) else (if u.val < 219 then (if u.val < 218 then 17 else 17) else (if u.val < 220 then 17 else (if u.val < 221 then 17 else 17)))) else 17
  | ⟨214, _⟩ => if 214 ≤ u.val ∧ u.val < 222 then (if u.val < 218 then (if u.val < 216 then (if u.val < 215 then 0 else 17) else (if u.val < 217 then 17 else 17)) else (if u.val < 220 then (if u.val < 219 then 17 else 17) else (if u.val < 221 then 17 else 17))) else 17
  | ⟨222, _⟩ => if 222 ≤ u.val ∧ u.val < 237 then (if u.val < 229 then (if u.val < 225 then (if u.val < 223 then 0 else (if u.val < 224 then 3 else 1)) else (if u.val < 227 then (if u.val < 226 then 2 else 2) else (if u.val < 228 then 4 else 4))) else (if u.val < 233 then (if u.val < 231 then (if u.val < 230 then 3 else 3) else (if u.val < 232 then 1 else 2)) else (if u.val < 235 then (if u.val < 234 then 2 else 4) else (if u.val < 236 then 4 else 3)))) else 17
  | ⟨223, _⟩ => if 223 ≤ u.val ∧ u.val < 237 then (if u.val < 230 then (if u.val < 226 then (if u.val < 224 then 0 else (if u.val < 225 then 2 else 1)) else (if u.val < 228 then (if u.val < 227 then 2 else 2) else (if u.val < 229 then 1 else 2))) else (if u.val < 233 then (if u.val < 231 then 5 else (if u.val < 232 then 6 else 6)) else (if u.val < 235 then (if u.val < 234 then 5 else 3) else (if u.val < 236 then 4 else 4)))) else 17
  | ⟨224, _⟩ => if 224 ≤ u.val ∧ u.val < 237 then (if u.val < 230 then (if u.val < 227 then (if u.val < 225 then 0 else (if u.val < 226 then 1 else 1)) else (if u.val < 228 then 3 else (if u.val < 229 then 3 else 2))) else (if u.val < 233 then (if u.val < 231 then 6 else (if u.val < 232 then 7 else 7)) else (if u.val < 235 then (if u.val < 234 then 6 else 4) else (if u.val < 236 then 5 else 5)))) else 17
  | ⟨225, _⟩ => if 225 ≤ u.val ∧ u.val < 237 then (if u.val < 231 then (if u.val < 228 then (if u.val < 226 then 0 else (if u.val < 227 then 1 else 3)) else (if u.val < 229 then 3 else (if u.val < 230 then 2 else 6))) else (if u.val < 234 then (if u.val < 232 then 7 else (if u.val < 233 then 7 else 6)) else (if u.val < 235 then 4 else (if u.val < 236 then 5 else 5)))) else 17
  | ⟨226, _⟩ => if 226 ≤ u.val ∧ u.val < 237 then (if u.val < 231 then (if u.val < 228 then (if u.val < 227 then 0 else 2) else (if u.val < 229 then 2 else (if u.val < 230 then 1 else 5))) else (if u.val < 234 then (if u.val < 232 then 6 else (if u.val < 233 then 6 else 5)) else (if u.val < 235 then 3 else (if u.val < 236 then 4 else 4)))) else 17
  | ⟨227, _⟩ => if 227 ≤ u.val ∧ u.val < 237 then (if u.val < 232 then (if u.val < 229 then (if u.val < 228 then 0 else 1) else (if u.val < 230 then 1 else (if u.val < 231 then 3 else 4))) else (if u.val < 234 then (if u.val < 233 then 4 else 3) else (if u.val < 235 then 1 else (if u.val < 236 then 2 else 2)))) else 17
  | ⟨228, _⟩ => if 228 ≤ u.val ∧ u.val < 237 then (if u.val < 232 then (if u.val < 230 then (if u.val < 229 then 0 else 1) else (if u.val < 231 then 17 else 17)) else (if u.val < 234 then (if u.val < 233 then 17 else 17) else (if u.val < 235 then 17 else (if u.val < 236 then 17 else 17)))) else 17
  | ⟨229, _⟩ => if 229 ≤ u.val ∧ u.val < 237 then (if u.val < 233 then (if u.val < 231 then (if u.val < 230 then 0 else 17) else (if u.val < 232 then 17 else 17)) else (if u.val < 235 then (if u.val < 234 then 17 else 17) else (if u.val < 236 then 17 else 17))) else 17
  | ⟨244, _⟩ => if 244 ≤ u.val ∧ u.val < 259 then (if u.val < 251 then (if u.val < 247 then (if u.val < 245 then 0 else (if u.val < 246 then 3 else 1)) else (if u.val < 249 then (if u.val < 248 then 2 else 2) else (if u.val < 250 then 4 else 4))) else (if u.val < 255 then (if u.val < 253 then (if u.val < 252 then 3 else 3) else (if u.val < 254 then 1 else 2)) else (if u.val < 257 then (if u.val < 256 then 2 else 4) else (if u.val < 258 then 4 else 3)))) else 17
  | ⟨245, _⟩ => if 245 ≤ u.val ∧ u.val < 259 then (if u.val < 252 then (if u.val < 248 then (if u.val < 246 then 0 else (if u.val < 247 then 2 else 1)) else (if u.val < 250 then (if u.val < 249 then 2 else 2) else (if u.val < 251 then 1 else 2))) else (if u.val < 255 then (if u.val < 253 then 5 else (if u.val < 254 then 6 else 6)) else (if u.val < 257 then (if u.val < 256 then 5 else 3) else (if u.val < 258 then 4 else 4)))) else 17
  | ⟨246, _⟩ => if 246 ≤ u.val ∧ u.val < 259 then (if u.val < 252 then (if u.val < 249 then (if u.val < 247 then 0 else (if u.val < 248 then 1 else 1)) else (if u.val < 250 then 3 else (if u.val < 251 then 3 else 2))) else (if u.val < 255 then (if u.val < 253 then 6 else (if u.val < 254 then 7 else 7)) else (if u.val < 257 then (if u.val < 256 then 6 else 4) else (if u.val < 258 then 5 else 5)))) else 17
  | ⟨247, _⟩ => if 247 ≤ u.val ∧ u.val < 259 then (if u.val < 253 then (if u.val < 250 then (if u.val < 248 then 0 else (if u.val < 249 then 1 else 3)) else (if u.val < 251 then 3 else (if u.val < 252 then 2 else 6))) else (if u.val < 256 then (if u.val < 254 then 7 else (if u.val < 255 then 7 else 6)) else (if u.val < 257 then 4 else (if u.val < 258 then 5 else 5)))) else 17
  | ⟨248, _⟩ => if 248 ≤ u.val ∧ u.val < 259 then (if u.val < 253 then (if u.val < 250 then (if u.val < 249 then 0 else 2) else (if u.val < 251 then 2 else (if u.val < 252 then 1 else 5))) else (if u.val < 256 then (if u.val < 254 then 6 else (if u.val < 255 then 6 else 5)) else (if u.val < 257 then 3 else (if u.val < 258 then 4 else 4)))) else 17
  | ⟨249, _⟩ => if 249 ≤ u.val ∧ u.val < 259 then (if u.val < 254 then (if u.val < 251 then (if u.val < 250 then 0 else 1) else (if u.val < 252 then 1 else (if u.val < 253 then 3 else 4))) else (if u.val < 256 then (if u.val < 255 then 4 else 3) else (if u.val < 257 then 1 else (if u.val < 258 then 2 else 2)))) else 17
  | ⟨250, _⟩ => if 250 ≤ u.val ∧ u.val < 259 then (if u.val < 254 then (if u.val < 252 then (if u.val < 251 then 0 else 1) else (if u.val < 253 then 17 else 17)) else (if u.val < 256 then (if u.val < 255 then 17 else 17) else (if u.val < 257 then 17 else (if u.val < 258 then 17 else 17)))) else 17
  | ⟨251, _⟩ => if 251 ≤ u.val ∧ u.val < 259 then (if u.val < 255 then (if u.val < 253 then (if u.val < 252 then 0 else 17) else (if u.val < 254 then 17 else 17)) else (if u.val < 257 then (if u.val < 256 then 17 else 17) else (if u.val < 258 then 17 else 17))) else 17
  | ⟨259, _⟩ => if 259 ≤ u.val ∧ u.val < 274 then (if u.val < 266 then (if u.val < 262 then (if u.val < 260 then 0 else (if u.val < 261 then 3 else 1)) else (if u.val < 264 then (if u.val < 263 then 2 else 2) else (if u.val < 265 then 4 else 4))) else (if u.val < 270 then (if u.val < 268 then (if u.val < 267 then 3 else 3) else (if u.val < 269 then 1 else 2)) else (if u.val < 272 then (if u.val < 271 then 2 else 4) else (if u.val < 273 then 4 else 3)))) else 17
  | ⟨260, _⟩ => if 260 ≤ u.val ∧ u.val < 274 then (if u.val < 267 then (if u.val < 263 then (if u.val < 261 then 0 else (if u.val < 262 then 2 else 1)) else (if u.val < 265 then (if u.val < 264 then 2 else 2) else (if u.val < 266 then 1 else 2))) else (if u.val < 270 then (if u.val < 268 then 5 else (if u.val < 269 then 6 else 6)) else (if u.val < 272 then (if u.val < 271 then 5 else 3) else (if u.val < 273 then 4 else 4)))) else 17
  | ⟨261, _⟩ => if 261 ≤ u.val ∧ u.val < 274 then (if u.val < 267 then (if u.val < 264 then (if u.val < 262 then 0 else (if u.val < 263 then 1 else 1)) else (if u.val < 265 then 3 else (if u.val < 266 then 3 else 2))) else (if u.val < 270 then (if u.val < 268 then 6 else (if u.val < 269 then 7 else 7)) else (if u.val < 272 then (if u.val < 271 then 6 else 4) else (if u.val < 273 then 5 else 5)))) else 17
  | ⟨262, _⟩ => if 262 ≤ u.val ∧ u.val < 274 then (if u.val < 268 then (if u.val < 265 then (if u.val < 263 then 0 else (if u.val < 264 then 1 else 3)) else (if u.val < 266 then 3 else (if u.val < 267 then 2 else 6))) else (if u.val < 271 then (if u.val < 269 then 7 else (if u.val < 270 then 7 else 6)) else (if u.val < 272 then 4 else (if u.val < 273 then 5 else 5)))) else 17
  | ⟨263, _⟩ => if 263 ≤ u.val ∧ u.val < 274 then (if u.val < 268 then (if u.val < 265 then (if u.val < 264 then 0 else 2) else (if u.val < 266 then 2 else (if u.val < 267 then 1 else 5))) else (if u.val < 271 then (if u.val < 269 then 6 else (if u.val < 270 then 6 else 5)) else (if u.val < 272 then 3 else (if u.val < 273 then 4 else 4)))) else 17
  | ⟨264, _⟩ => if 264 ≤ u.val ∧ u.val < 274 then (if u.val < 269 then (if u.val < 266 then (if u.val < 265 then 0 else 1) else (if u.val < 267 then 1 else (if u.val < 268 then 3 else 4))) else (if u.val < 271 then (if u.val < 270 then 4 else 3) else (if u.val < 272 then 1 else (if u.val < 273 then 2 else 2)))) else 17
  | ⟨265, _⟩ => if 265 ≤ u.val ∧ u.val < 274 then (if u.val < 269 then (if u.val < 267 then (if u.val < 266 then 0 else 1) else (if u.val < 268 then 17 else 17)) else (if u.val < 271 then (if u.val < 270 then 17 else 17) else (if u.val < 272 then 17 else (if u.val < 273 then 17 else 17)))) else 17
  | ⟨266, _⟩ => if 266 ≤ u.val ∧ u.val < 274 then (if u.val < 270 then (if u.val < 268 then (if u.val < 267 then 0 else 17) else (if u.val < 269 then 17 else 17)) else (if u.val < 272 then (if u.val < 271 then 17 else 17) else (if u.val < 273 then 17 else 17))) else 17
  | ⟨281, _⟩ => if 281 ≤ u.val ∧ u.val < 296 then (if u.val < 288 then (if u.val < 284 then (if u.val < 282 then 0 else (if u.val < 283 then 3 else 1)) else (if u.val < 286 then (if u.val < 285 then 2 else 2) else (if u.val < 287 then 4 else 4))) else (if u.val < 292 then (if u.val < 290 then (if u.val < 289 then 3 else 3) else (if u.val < 291 then 1 else 2)) else (if u.val < 294 then (if u.val < 293 then 2 else 4) else (if u.val < 295 then 4 else 3)))) else 17
  | ⟨282, _⟩ => if 282 ≤ u.val ∧ u.val < 296 then (if u.val < 289 then (if u.val < 285 then (if u.val < 283 then 0 else (if u.val < 284 then 2 else 1)) else (if u.val < 287 then (if u.val < 286 then 2 else 2) else (if u.val < 288 then 1 else 2))) else (if u.val < 292 then (if u.val < 290 then 5 else (if u.val < 291 then 6 else 6)) else (if u.val < 294 then (if u.val < 293 then 5 else 3) else (if u.val < 295 then 4 else 4)))) else 17
  | ⟨283, _⟩ => if 283 ≤ u.val ∧ u.val < 296 then (if u.val < 289 then (if u.val < 286 then (if u.val < 284 then 0 else (if u.val < 285 then 1 else 1)) else (if u.val < 287 then 3 else (if u.val < 288 then 3 else 2))) else (if u.val < 292 then (if u.val < 290 then 6 else (if u.val < 291 then 7 else 7)) else (if u.val < 294 then (if u.val < 293 then 6 else 4) else (if u.val < 295 then 5 else 5)))) else 17
  | ⟨284, _⟩ => if 284 ≤ u.val ∧ u.val < 296 then (if u.val < 290 then (if u.val < 287 then (if u.val < 285 then 0 else (if u.val < 286 then 1 else 3)) else (if u.val < 288 then 3 else (if u.val < 289 then 2 else 6))) else (if u.val < 293 then (if u.val < 291 then 7 else (if u.val < 292 then 7 else 6)) else (if u.val < 294 then 4 else (if u.val < 295 then 5 else 5)))) else 17
  | ⟨285, _⟩ => if 285 ≤ u.val ∧ u.val < 296 then (if u.val < 290 then (if u.val < 287 then (if u.val < 286 then 0 else 2) else (if u.val < 288 then 2 else (if u.val < 289 then 1 else 5))) else (if u.val < 293 then (if u.val < 291 then 6 else (if u.val < 292 then 6 else 5)) else (if u.val < 294 then 3 else (if u.val < 295 then 4 else 4)))) else 17
  | ⟨286, _⟩ => if 286 ≤ u.val ∧ u.val < 296 then (if u.val < 291 then (if u.val < 288 then (if u.val < 287 then 0 else 1) else (if u.val < 289 then 1 else (if u.val < 290 then 3 else 4))) else (if u.val < 293 then (if u.val < 292 then 4 else 3) else (if u.val < 294 then 1 else (if u.val < 295 then 2 else 2)))) else 17
  | ⟨287, _⟩ => if 287 ≤ u.val ∧ u.val < 296 then (if u.val < 291 then (if u.val < 289 then (if u.val < 288 then 0 else 1) else (if u.val < 290 then 17 else 17)) else (if u.val < 293 then (if u.val < 292 then 17 else 17) else (if u.val < 294 then 17 else (if u.val < 295 then 17 else 17)))) else 17
  | ⟨288, _⟩ => if 288 ≤ u.val ∧ u.val < 296 then (if u.val < 292 then (if u.val < 290 then (if u.val < 289 then 0 else 17) else (if u.val < 291 then 17 else 17)) else (if u.val < 294 then (if u.val < 293 then 17 else 17) else (if u.val < 295 then 17 else 17))) else 17
  | ⟨296, _⟩ => if 296 ≤ u.val ∧ u.val < 311 then (if u.val < 303 then (if u.val < 299 then (if u.val < 297 then 0 else (if u.val < 298 then 3 else 1)) else (if u.val < 301 then (if u.val < 300 then 2 else 2) else (if u.val < 302 then 4 else 4))) else (if u.val < 307 then (if u.val < 305 then (if u.val < 304 then 3 else 3) else (if u.val < 306 then 1 else 2)) else (if u.val < 309 then (if u.val < 308 then 2 else 4) else (if u.val < 310 then 4 else 3)))) else 17
  | ⟨297, _⟩ => if 297 ≤ u.val ∧ u.val < 311 then (if u.val < 304 then (if u.val < 300 then (if u.val < 298 then 0 else (if u.val < 299 then 2 else 1)) else (if u.val < 302 then (if u.val < 301 then 2 else 2) else (if u.val < 303 then 1 else 2))) else (if u.val < 307 then (if u.val < 305 then 5 else (if u.val < 306 then 6 else 6)) else (if u.val < 309 then (if u.val < 308 then 5 else 3) else (if u.val < 310 then 4 else 4)))) else 17
  | ⟨298, _⟩ => if 298 ≤ u.val ∧ u.val < 311 then (if u.val < 304 then (if u.val < 301 then (if u.val < 299 then 0 else (if u.val < 300 then 1 else 1)) else (if u.val < 302 then 3 else (if u.val < 303 then 3 else 2))) else (if u.val < 307 then (if u.val < 305 then 6 else (if u.val < 306 then 7 else 7)) else (if u.val < 309 then (if u.val < 308 then 6 else 4) else (if u.val < 310 then 5 else 5)))) else 17
  | ⟨299, _⟩ => if 299 ≤ u.val ∧ u.val < 311 then (if u.val < 305 then (if u.val < 302 then (if u.val < 300 then 0 else (if u.val < 301 then 1 else 3)) else (if u.val < 303 then 3 else (if u.val < 304 then 2 else 6))) else (if u.val < 308 then (if u.val < 306 then 7 else (if u.val < 307 then 7 else 6)) else (if u.val < 309 then 4 else (if u.val < 310 then 5 else 5)))) else 17
  | ⟨300, _⟩ => if 300 ≤ u.val ∧ u.val < 311 then (if u.val < 305 then (if u.val < 302 then (if u.val < 301 then 0 else 2) else (if u.val < 303 then 2 else (if u.val < 304 then 1 else 5))) else (if u.val < 308 then (if u.val < 306 then 6 else (if u.val < 307 then 6 else 5)) else (if u.val < 309 then 3 else (if u.val < 310 then 4 else 4)))) else 17
  | ⟨301, _⟩ => if 301 ≤ u.val ∧ u.val < 311 then (if u.val < 306 then (if u.val < 303 then (if u.val < 302 then 0 else 1) else (if u.val < 304 then 1 else (if u.val < 305 then 3 else 4))) else (if u.val < 308 then (if u.val < 307 then 4 else 3) else (if u.val < 309 then 1 else (if u.val < 310 then 2 else 2)))) else 17
  | ⟨302, _⟩ => if 302 ≤ u.val ∧ u.val < 311 then (if u.val < 306 then (if u.val < 304 then (if u.val < 303 then 0 else 1) else (if u.val < 305 then 17 else 17)) else (if u.val < 308 then (if u.val < 307 then 17 else 17) else (if u.val < 309 then 17 else (if u.val < 310 then 17 else 17)))) else 17
  | ⟨303, _⟩ => if 303 ≤ u.val ∧ u.val < 311 then (if u.val < 307 then (if u.val < 305 then (if u.val < 304 then 0 else 17) else (if u.val < 306 then 17 else 17)) else (if u.val < 309 then (if u.val < 308 then 17 else 17) else (if u.val < 310 then 17 else 17))) else 17
  | ⟨318, _⟩ => if 318 ≤ u.val ∧ u.val < 333 then (if u.val < 325 then (if u.val < 321 then (if u.val < 319 then 0 else (if u.val < 320 then 3 else 1)) else (if u.val < 323 then (if u.val < 322 then 2 else 2) else (if u.val < 324 then 4 else 4))) else (if u.val < 329 then (if u.val < 327 then (if u.val < 326 then 3 else 3) else (if u.val < 328 then 1 else 2)) else (if u.val < 331 then (if u.val < 330 then 2 else 4) else (if u.val < 332 then 4 else 3)))) else 17
  | ⟨319, _⟩ => if 319 ≤ u.val ∧ u.val < 333 then (if u.val < 326 then (if u.val < 322 then (if u.val < 320 then 0 else (if u.val < 321 then 2 else 1)) else (if u.val < 324 then (if u.val < 323 then 2 else 2) else (if u.val < 325 then 1 else 2))) else (if u.val < 329 then (if u.val < 327 then 5 else (if u.val < 328 then 6 else 6)) else (if u.val < 331 then (if u.val < 330 then 5 else 3) else (if u.val < 332 then 4 else 4)))) else 17
  | ⟨320, _⟩ => if 320 ≤ u.val ∧ u.val < 333 then (if u.val < 326 then (if u.val < 323 then (if u.val < 321 then 0 else (if u.val < 322 then 1 else 1)) else (if u.val < 324 then 3 else (if u.val < 325 then 3 else 2))) else (if u.val < 329 then (if u.val < 327 then 6 else (if u.val < 328 then 7 else 7)) else (if u.val < 331 then (if u.val < 330 then 6 else 4) else (if u.val < 332 then 5 else 5)))) else 17
  | ⟨321, _⟩ => if 321 ≤ u.val ∧ u.val < 333 then (if u.val < 327 then (if u.val < 324 then (if u.val < 322 then 0 else (if u.val < 323 then 1 else 3)) else (if u.val < 325 then 3 else (if u.val < 326 then 2 else 6))) else (if u.val < 330 then (if u.val < 328 then 7 else (if u.val < 329 then 7 else 6)) else (if u.val < 331 then 4 else (if u.val < 332 then 5 else 5)))) else 17
  | ⟨322, _⟩ => if 322 ≤ u.val ∧ u.val < 333 then (if u.val < 327 then (if u.val < 324 then (if u.val < 323 then 0 else 2) else (if u.val < 325 then 2 else (if u.val < 326 then 1 else 5))) else (if u.val < 330 then (if u.val < 328 then 6 else (if u.val < 329 then 6 else 5)) else (if u.val < 331 then 3 else (if u.val < 332 then 4 else 4)))) else 17
  | ⟨323, _⟩ => if 323 ≤ u.val ∧ u.val < 333 then (if u.val < 328 then (if u.val < 325 then (if u.val < 324 then 0 else 1) else (if u.val < 326 then 1 else (if u.val < 327 then 3 else 4))) else (if u.val < 330 then (if u.val < 329 then 4 else 3) else (if u.val < 331 then 1 else (if u.val < 332 then 2 else 2)))) else 17
  | ⟨324, _⟩ => if 324 ≤ u.val ∧ u.val < 333 then (if u.val < 328 then (if u.val < 326 then (if u.val < 325 then 0 else 1) else (if u.val < 327 then 17 else 17)) else (if u.val < 330 then (if u.val < 329 then 17 else 17) else (if u.val < 331 then 17 else (if u.val < 332 then 17 else 17)))) else 17
  | ⟨325, _⟩ => if 325 ≤ u.val ∧ u.val < 333 then (if u.val < 329 then (if u.val < 327 then (if u.val < 326 then 0 else 17) else (if u.val < 328 then 17 else 17)) else (if u.val < 331 then (if u.val < 330 then 17 else 17) else (if u.val < 332 then 17 else 17))) else 17
  | ⟨333, _⟩ => if 333 ≤ u.val ∧ u.val < 348 then (if u.val < 340 then (if u.val < 336 then (if u.val < 334 then 0 else (if u.val < 335 then 3 else 1)) else (if u.val < 338 then (if u.val < 337 then 2 else 2) else (if u.val < 339 then 4 else 4))) else (if u.val < 344 then (if u.val < 342 then (if u.val < 341 then 3 else 3) else (if u.val < 343 then 1 else 2)) else (if u.val < 346 then (if u.val < 345 then 2 else 4) else (if u.val < 347 then 4 else 3)))) else 17
  | ⟨334, _⟩ => if 334 ≤ u.val ∧ u.val < 348 then (if u.val < 341 then (if u.val < 337 then (if u.val < 335 then 0 else (if u.val < 336 then 2 else 1)) else (if u.val < 339 then (if u.val < 338 then 2 else 2) else (if u.val < 340 then 1 else 2))) else (if u.val < 344 then (if u.val < 342 then 5 else (if u.val < 343 then 6 else 6)) else (if u.val < 346 then (if u.val < 345 then 5 else 3) else (if u.val < 347 then 4 else 4)))) else 17
  | ⟨335, _⟩ => if 335 ≤ u.val ∧ u.val < 348 then (if u.val < 341 then (if u.val < 338 then (if u.val < 336 then 0 else (if u.val < 337 then 1 else 1)) else (if u.val < 339 then 3 else (if u.val < 340 then 3 else 2))) else (if u.val < 344 then (if u.val < 342 then 6 else (if u.val < 343 then 7 else 7)) else (if u.val < 346 then (if u.val < 345 then 6 else 4) else (if u.val < 347 then 5 else 5)))) else 17
  | ⟨336, _⟩ => if 336 ≤ u.val ∧ u.val < 348 then (if u.val < 342 then (if u.val < 339 then (if u.val < 337 then 0 else (if u.val < 338 then 1 else 3)) else (if u.val < 340 then 3 else (if u.val < 341 then 2 else 6))) else (if u.val < 345 then (if u.val < 343 then 7 else (if u.val < 344 then 7 else 6)) else (if u.val < 346 then 4 else (if u.val < 347 then 5 else 5)))) else 17
  | ⟨337, _⟩ => if 337 ≤ u.val ∧ u.val < 348 then (if u.val < 342 then (if u.val < 339 then (if u.val < 338 then 0 else 2) else (if u.val < 340 then 2 else (if u.val < 341 then 1 else 5))) else (if u.val < 345 then (if u.val < 343 then 6 else (if u.val < 344 then 6 else 5)) else (if u.val < 346 then 3 else (if u.val < 347 then 4 else 4)))) else 17
  | ⟨338, _⟩ => if 338 ≤ u.val ∧ u.val < 348 then (if u.val < 343 then (if u.val < 340 then (if u.val < 339 then 0 else 1) else (if u.val < 341 then 1 else (if u.val < 342 then 3 else 4))) else (if u.val < 345 then (if u.val < 344 then 4 else 3) else (if u.val < 346 then 1 else (if u.val < 347 then 2 else 2)))) else 17
  | ⟨339, _⟩ => if 339 ≤ u.val ∧ u.val < 348 then (if u.val < 343 then (if u.val < 341 then (if u.val < 340 then 0 else 1) else (if u.val < 342 then 17 else 17)) else (if u.val < 345 then (if u.val < 344 then 17 else 17) else (if u.val < 346 then 17 else (if u.val < 347 then 17 else 17)))) else 17
  | ⟨340, _⟩ => if 340 ≤ u.val ∧ u.val < 348 then (if u.val < 344 then (if u.val < 342 then (if u.val < 341 then 0 else 17) else (if u.val < 343 then 17 else 17)) else (if u.val < 346 then (if u.val < 345 then 17 else 17) else (if u.val < 347 then 17 else 17))) else 17
  | ⟨355, _⟩ => if 355 ≤ u.val ∧ u.val < 370 then (if u.val < 362 then (if u.val < 358 then (if u.val < 356 then 0 else (if u.val < 357 then 3 else 1)) else (if u.val < 360 then (if u.val < 359 then 2 else 2) else (if u.val < 361 then 4 else 4))) else (if u.val < 366 then (if u.val < 364 then (if u.val < 363 then 3 else 3) else (if u.val < 365 then 1 else 2)) else (if u.val < 368 then (if u.val < 367 then 2 else 4) else (if u.val < 369 then 4 else 3)))) else 17
  | ⟨356, _⟩ => if 356 ≤ u.val ∧ u.val < 370 then (if u.val < 363 then (if u.val < 359 then (if u.val < 357 then 0 else (if u.val < 358 then 2 else 1)) else (if u.val < 361 then (if u.val < 360 then 2 else 2) else (if u.val < 362 then 1 else 2))) else (if u.val < 366 then (if u.val < 364 then 5 else (if u.val < 365 then 6 else 6)) else (if u.val < 368 then (if u.val < 367 then 5 else 3) else (if u.val < 369 then 4 else 4)))) else 17
  | ⟨357, _⟩ => if 357 ≤ u.val ∧ u.val < 370 then (if u.val < 363 then (if u.val < 360 then (if u.val < 358 then 0 else (if u.val < 359 then 1 else 1)) else (if u.val < 361 then 3 else (if u.val < 362 then 3 else 2))) else (if u.val < 366 then (if u.val < 364 then 6 else (if u.val < 365 then 7 else 7)) else (if u.val < 368 then (if u.val < 367 then 6 else 4) else (if u.val < 369 then 5 else 5)))) else 17
  | ⟨358, _⟩ => if 358 ≤ u.val ∧ u.val < 370 then (if u.val < 364 then (if u.val < 361 then (if u.val < 359 then 0 else (if u.val < 360 then 1 else 3)) else (if u.val < 362 then 3 else (if u.val < 363 then 2 else 6))) else (if u.val < 367 then (if u.val < 365 then 7 else (if u.val < 366 then 7 else 6)) else (if u.val < 368 then 4 else (if u.val < 369 then 5 else 5)))) else 17
  | ⟨359, _⟩ => if 359 ≤ u.val ∧ u.val < 370 then (if u.val < 364 then (if u.val < 361 then (if u.val < 360 then 0 else 2) else (if u.val < 362 then 2 else (if u.val < 363 then 1 else 5))) else (if u.val < 367 then (if u.val < 365 then 6 else (if u.val < 366 then 6 else 5)) else (if u.val < 368 then 3 else (if u.val < 369 then 4 else 4)))) else 17
  | ⟨360, _⟩ => if 360 ≤ u.val ∧ u.val < 370 then (if u.val < 365 then (if u.val < 362 then (if u.val < 361 then 0 else 1) else (if u.val < 363 then 1 else (if u.val < 364 then 3 else 4))) else (if u.val < 367 then (if u.val < 366 then 4 else 3) else (if u.val < 368 then 1 else (if u.val < 369 then 2 else 2)))) else 17
  | ⟨361, _⟩ => if 361 ≤ u.val ∧ u.val < 370 then (if u.val < 365 then (if u.val < 363 then (if u.val < 362 then 0 else 1) else (if u.val < 364 then 17 else 17)) else (if u.val < 367 then (if u.val < 366 then 17 else 17) else (if u.val < 368 then 17 else (if u.val < 369 then 17 else 17)))) else 17
  | ⟨362, _⟩ => if 362 ≤ u.val ∧ u.val < 370 then (if u.val < 366 then (if u.val < 364 then (if u.val < 363 then 0 else 17) else (if u.val < 365 then 17 else 17)) else (if u.val < 368 then (if u.val < 367 then 17 else 17) else (if u.val < 369 then 17 else 17))) else 17
  | _ => 0

private def isActiveIntraTarget (t : Fin 370) : Bool :=
  let b := block t; decide (8 ≤ blockStart b + blockCard b - t.val)

private lemma block_bounds : ∀ u : Fin 370, blockStart (block u) ≤ u.val ∧ u.val < blockStart (block u) + blockCard (block u) := by decide
private lemma intraDist_self : ∀ t : Fin 370, isActiveIntraTarget t = true → intraDist t t = 0 := by decide
set_option maxHeartbeats 2000000 in
private lemma intraDist_lip_offset : ∀ (t : Fin 370) (off : Fin 15) (i : Fin 3), isActiveIntraTarget t = true → (h : blockStart (block t) + off.val < 370) → block ⟨blockStart (block t) + off.val, h⟩ = block t → block (rot ⟨blockStart (block t) + off.val, h⟩ i) = block t → t.val ≤ blockStart (block t) + off.val → t.val ≤ (rot ⟨blockStart (block t) + off.val, h⟩ i).val → intraDist t (rot ⟨blockStart (block t) + off.val, h⟩ i) ≤ intraDist t ⟨blockStart (block t) + off.val, h⟩ + 1 := by decide

private lemma intraDist_le_walk_len {t cur : Fin 370} (hact : isActiveIntraTarget t = true) (w : deVallibusF5_370.Walk cur t)
    (hstay : ∀ z ∈ w.support, block z = block t ∧ t.val ≤ z.val) : intraDist t cur ≤ w.length := by
  have hlip : ∀ x y : Fin 370, deVallibusF5_370.Adj x y → (block x = block t ∧ t.val ≤ x.val) → (block y = block t ∧ t.val ≤ y.val) → intraDist t y ≤ intraDist t x + 1 := by
    intro x y hxy hx hy; rcases (adj_iff_exists_rot x y).mp hxy with ⟨i, rfl⟩
    have hbx := block_bounds x; rw [hx.1] at hbx
    have hcard_le := blockCard_le_max (block t)
    let off : Fin 15 := ⟨x.val - blockStart (block t), by omega⟩
    have hsum : blockStart (block t) + off.val = x.val := by dsimp [off]; omega
    have hx_eq : (⟨blockStart (block t) + off.val, by omega⟩ : Fin 370) = x := Fin.ext hsum
    have h := intraDist_lip_offset t off i hact (by omega) (by rw [hx_eq]; exact hx.1) (by rw [hx_eq]; exact hy.1) (by omega) (by rw [hx_eq]; exact hy.2)
    simpa only [hx_eq] using h
  have hrev_in : ∀ z ∈ w.reverse.support, block z = block t ∧ t.val ≤ z.val := fun z hz => hstay z (by simpa [Walk.support_reverse] using hz)
  have hpot := walk_length_ge_potential (fun z => block z = block t ∧ t.val ≤ z.val) (intraDist t) hlip w.reverse hrev_in
  rw [Walk.length_reverse, intraDist_self t hact] at hpot; omega

private def noIntraPath (b : Fin 30) (target : Fin 370) : ℕ → Fin 370 → List (Fin 370) → Bool
  | 0, cur, _ => cur != target
  | rem + 1, cur, vis =>
    if rem + 1 < intraDist target cur then true
    else
      let ok (i : Fin 3) : Bool :=
        let nxt := rot cur i
        if block nxt == b then
          if rem == 0 then nxt != target
          else if target.val < nxt.val && !(vis.elem nxt) then
            noIntraPath b target rem nxt (nxt :: vis)
          else true
        else true
      ok 0 && ok 1 && ok 2

private lemma noIntraPath_sound (b : Fin 30) (target : Fin 370) (hbt : block target = b) (hact : isActiveIntraTarget target = true) :
    ∀ (rem : ℕ) {cur : Fin 370} (w : deVallibusF5_370.Walk cur target) (vis : List (Fin 370)),
      w.length = rem → rem ≥ 1 →
      w.support.tail.Nodup →
      (∀ z ∈ w.support, block z = b ∧ target.val ≤ z.val) →
      (∀ z ∈ w.support.tail.dropLast, z ∉ vis) →
      noIntraPath b target rem cur vis = true → False := by
  intro rem; induction rem with
  | zero => intro _ _ _ _ hge; omega
  | succ rem ih =>
    intro cur w vis hlen _ hnd hstay hdisj hchk
    have hdist : intraDist target cur ≤ rem + 1 := hlen ▸ intraDist_le_walk_len hact w (by simpa [hbt] using hstay)
    have hnotlt : ¬ (rem + 1 < intraDist target cur) := by omega
    simp only [noIntraPath, hnotlt, ↓reduceIte] at hchk
    rw [Bool.and_eq_true, Bool.and_eq_true] at hchk
    cases w with
    | nil => simp at hlen
    | cons h w' =>
      rename_i nxt
      rcases (adj_iff_exists_rot cur nxt).mp h with ⟨i, hi⟩
      have hoki : (if block (rot cur i) == b then (if rem == 0 then rot cur i != target else if target.val < (rot cur i).val && !(vis.elem (rot cur i)) then noIntraPath b target rem (rot cur i) (rot cur i :: vis) else true) else true) = true := by
        match i with
        | ⟨0, _⟩ => exact hchk.1.1
        | ⟨1, _⟩ => exact hchk.1.2
        | ⟨2, _⟩ => exact hchk.2
      rw [hi] at hoki
      have hbn : block nxt = b := (hstay nxt (by simp)).1
      simp only [hbn, beq_self_eq_true, ↓reduceIte] at hoki
      cases rem with
      | zero =>
        cases w' with
        | nil => simp at hoki
        | cons _ _ => simp at hlen
      | succ rem' =>
        cases w' with
        | nil => simp at hlen
        | cons h2 w'' =>
          rename_i nxt2
          have hw'len : (Walk.cons h2 w'').length = rem' + 1 := by simp only [Walk.length_cons] at hlen ⊢; omega
          have hnd_cons : (nxt :: w''.support).Nodup := by simpa [Walk.support_cons] using hnd
          have hne_t : nxt ≠ target := by
            intro heq; have hm : nxt ∈ w''.support := heq.symm ▸ Walk.end_mem_support w''
            exact (List.nodup_cons.mp hnd_cons).1 hm
          have hgt : target.val < nxt.val := by
            have hle := (hstay nxt (by simp)).2; have hne_v : nxt.val ≠ target.val := fun he => hne_t (Fin.ext he); omega
          have hnxt_in_dl : nxt ∈ (Walk.cons h (Walk.cons h2 w'')).support.tail.dropLast := by
            simp only [Walk.support_cons, List.tail_cons]
            rw [List.dropLast_cons_of_ne_nil (Walk.support_ne_nil w'')]; exact List.mem_cons_self
          have hnotv : nxt ∉ vis := hdisj nxt hnxt_in_dl
          have helem : vis.elem nxt = false := by
            cases he : vis.elem nxt with
            | false => rfl
            | true => exact absurd (List.elem_iff.mp he) hnotv
          simp only [Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte, hgt, decide_true, helem, Bool.not_false, Bool.and_self] at hoki
          have hnd_w' : (Walk.cons h2 w'').support.tail.Nodup := by simpa [Walk.support_cons] using (List.nodup_cons.mp hnd_cons).2
          have hstay_w' : ∀ z ∈ (Walk.cons h2 w'').support, block z = b ∧ target.val ≤ z.val := fun z hz => hstay z (List.mem_cons_of_mem cur hz)
          have hdisj_w' : ∀ z ∈ (Walk.cons h2 w'').support.tail.dropLast, z ∉ (nxt :: vis) := by
            intro z hz hm; simp only [List.mem_cons] at hm
            rcases hm with rfl | hm
            · simp only [Walk.support_cons, List.tail_cons] at hz
              exact (List.nodup_cons.mp hnd_cons).1 (List.dropLast_subset _ hz)
            · apply hdisj z _ hm
              simp only [Walk.support_cons, List.tail_cons] at hz ⊢
              rw [List.dropLast_cons_of_ne_nil (Walk.support_ne_nil w'')]; exact List.mem_cons_of_mem _ hz
          exact ih (Walk.cons h2 w'') (nxt :: vis) hw'len (by omega) hnd_w' hstay_w' hdisj_w' hoki

private lemma exists_min_vert (l : List (Fin 370)) (hne : l ≠ []) : ∃ m ∈ l, ∀ z ∈ l, m.val ≤ z.val := by
  induction l with
  | nil => exact absurd rfl hne
  | cons x tl ih =>
    cases tl with
    | nil => exact ⟨x, by simp, fun z hz => by simp only [List.mem_singleton] at hz; subst hz; exact le_rfl⟩
    | cons y tl' =>
      obtain ⟨m, hm, hmin⟩ := ih (by simp)
      by_cases hxm : x.val ≤ m.val
      · refine ⟨x, List.mem_cons_self, fun z hz => ?_⟩
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact le_rfl
        · exact hxm.trans (hmin z hz')
      · refine ⟨m, List.mem_cons_of_mem x hm, fun z hz => ?_⟩
        rcases List.mem_cons.mp hz with rfl | hz'
        · omega
        · exact hmin z hz'

private lemma getLast_tail_support {u : Fin 370} (q : deVallibusF5_370.Walk u u) (hne : q.support.tail ≠ []) : q.support.tail.getLast hne = u := by
  cases q with
  | nil => simp at hne
  | cons _ q' => simp [Walk.support_cons, Walk.getLast_support]

set_option maxHeartbeats 2000000 in
private lemma intra_no_C8_verified : ∀ t : Fin 370, isActiveIntraTarget t = true → noIntraPath (block t) t 8 t [t] = true := by decide

private lemma intra_block_no_C8 {u : Fin 370} (p : deVallibusF5_370.Walk u u) (hp : p.IsCycle) (hstay : ∀ z ∈ p.support, block z = block u) : p.length ≠ 8 := by
  intro hlen
  obtain ⟨m, hm, hmin⟩ := exists_min_vert p.support (Walk.support_ne_nil p)
  let q := p.rotate m hm
  have hq_cyc : q.IsCycle := hp.rotate hm
  have hq_len : q.length = 8 := by rw [Walk.length_rotate]; exact hlen
  have hq_stay : ∀ z ∈ q.support, block z = block m ∧ m.val ≤ z.val := by
    intro z hz; have hz' := (Walk.mem_support_rotate_iff p m hm).mp hz
    exact ⟨(hstay z hz').trans (hstay m hm).symm, hmin z hz'⟩
  have hact : isActiveIntraTarget m = true := by
    have hsub : q.support.tail.toFinset ⊆ Finset.univ.filter (fun z : Fin 370 => block z = block m ∧ m.val ≤ z.val) := by
      intro z hz; rw [List.mem_toFinset] at hz; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ z, hq_stay z (List.mem_of_mem_tail hz)⟩
    have hsub2 : Finset.univ.filter (fun z : Fin 370 => block z = block m ∧ m.val ≤ z.val) ⊆ Finset.univ.filter (fun z : Fin 370 => m.val ≤ z.val ∧ z.val < blockStart (block m) + blockCard (block m)) := by
      intro z hz; rw [Finset.mem_filter] at hz ⊢; refine ⟨Finset.mem_univ z, hz.2.2, ?_⟩
      have hb := block_bounds z; rw [hz.2.1] at hb; exact hb.2
    have hcard_f : (Finset.univ.filter (fun z : Fin 370 => m.val ≤ z.val ∧ z.val < blockStart (block m) + blockCard (block m))).card ≤ blockStart (block m) + blockCard (block m) - m.val := by
      have himg : (Finset.univ.filter (fun z : Fin 370 => m.val ≤ z.val ∧ z.val < blockStart (block m) + blockCard (block m))).image Fin.val ⊆ Finset.Ico m.val (blockStart (block m) + blockCard (block m)) := by
        intro x hx; rw [Finset.mem_image] at hx; rcases hx with ⟨z, hz, rfl⟩; rw [Finset.mem_filter] at hz; rw [Finset.mem_Ico]; exact hz.2
      have h1 := Finset.card_le_card himg
      rw [Finset.card_image_of_injective _ Fin.val_injective, Nat.card_Ico] at h1; exact h1
    have hcle := (Finset.card_le_card hsub).trans ((Finset.card_le_card hsub2).trans hcard_f)
    have hceq := List.toFinset_card_of_nodup hq_cyc.support_nodup
    have ht : q.support.tail.length = q.length := by simp [Walk.length_support]
    simp only [isActiveIntraTarget, decide_eq_true_eq]; omega
  have htail_ne : q.support.tail ≠ [] := by
    intro hnil; have ht : q.support.tail.length = q.length := by simp [Walk.length_support]
    rw [hnil] at ht; simp at ht; omega
  have hdisj : ∀ z ∈ q.support.tail.dropLast, z ∉ [m] := by
    intro z hz hm'; simp only [List.mem_singleton] at hm'; rw [hm'] at hz
    have hlast : q.support.tail.getLast htail_ne = m := getLast_tail_support q htail_ne
    have hsplit : q.support.tail = q.support.tail.dropLast ++ [m] := by
      conv_lhs => rw [← List.dropLast_append_getLast htail_ne]
      rw [hlast]
    have hnd := hq_cyc.support_nodup; rw [hsplit] at hnd
    exact (List.nodup_append.mp hnd).2.2 m hz m (by simp) rfl
  exact noIntraPath_sound (block m) m rfl hact 8 q [m] hq_len (by omega) hq_cyc.support_nodup hq_stay hdisj (intra_no_C8_verified m hact)

theorem deVallibusF5_370_no_C8 : ∀ (u : Fin 370) (p : deVallibusF5_370.Walk u u), p.IsCycle → p.length ≠ 8 := by
  intro u p hp hlen
  by_cases hcross : ∃ w ∈ p.support, block w ≠ block u
  · have hge := deVallibusF5_370_crossing_cycle_ge_33 p hp hcross; omega
  · push Not at hcross
    exact intra_block_no_C8 p hp hcross hlen

theorem deVallibusF5_370_no_C16 : ∀ (u : Fin 370) (p : deVallibusF5_370.Walk u u), p.IsCycle → p.length ≠ 16 := by
  intro u p hp hlen
  by_cases hcross : ∃ w ∈ p.support, block w ≠ block u
  · have hge := deVallibusF5_370_crossing_cycle_ge_33 p hp hcross; omega
  · push Not at hcross
    have hle := intra_block_cycle_len_le_card p hp hcross
    have hmax : blockCard (block u) < 16 := by generalize block u = b; revert b; decide
    omega

theorem deVallibusF5_370_no_C32 : ∀ (u : Fin 370) (p : deVallibusF5_370.Walk u u), p.IsCycle → p.length ≠ 32 := by
  intro u p hp hlen
  by_cases hcross : ∃ w ∈ p.support, block w ≠ block u
  · have hge := deVallibusF5_370_crossing_cycle_ge_33 p hp hcross; omega
  · push Not at hcross
    have hle := intra_block_cycle_len_le_card p hp hcross
    have hmax : blockCard (block u) < 32 := by generalize block u = b; revert b; decide
    omega

theorem deVallibusF5_370_no_forbidden_cycles : ∀ (u : Fin 370) (p : deVallibusF5_370.Walk u u), p.IsCycle → p.length ≠ 4 ∧ p.length ≠ 8 ∧ p.length ≠ 16 ∧ p.length ≠ 32 :=
  fun u p hp => ⟨deVallibusF5_370_no_C4 u p hp, deVallibusF5_370_no_C8 u p hp, deVallibusF5_370_no_C16 u p hp, deVallibusF5_370_no_C32 u p hp⟩


theorem deVallibusF5_370_no_C4_C8_C16_C32 : ∀ (u : Fin 370) (p : deVallibusF5_370.Walk u u), p.IsCycle → p.length ≠ 4 ∧ p.length ≠ 8 ∧ p.length ≠ 16 ∧ p.length ≠ 32 :=
  deVallibusF5_370_no_forbidden_cycles

/-! ## Section 5. Explicit `C_64` Sharpness Witness -/

private def chainAdj : Fin 370 → List (Fin 370) → Fin 370 → Bool
  | u, [], v => adjBool u v
  | u, w :: tl, v => adjBool u w && chainAdj w tl v

private def chainEdges : Fin 370 → List (Fin 370) → Fin 370 → List (Sym2 (Fin 370))
  | u, [], v => [s(u, v)]
  | u, w :: tl, v => s(u, w) :: chainEdges w tl v

private lemma adj_of_bool {u v : Fin 370} (h : adjBool u v = true) : deVallibusF5_370.Adj u v := h

private def walkOfChain : ∀ (u : Fin 370) (l : List (Fin 370)) (v : Fin 370), chainAdj u l v = true → deVallibusF5_370.Walk u v
  | _, [], _, h => .cons (adj_of_bool h) .nil
  | _, w :: tl, v, h => .cons (adj_of_bool ((Bool.and_eq_true _ _).mp h).1) (walkOfChain w tl v ((Bool.and_eq_true _ _).mp h).2)

private lemma walkOfChain_length (u : Fin 370) (l : List (Fin 370)) (v : Fin 370) (h) : (walkOfChain u l v h).length = l.length + 1 := by
  induction l generalizing u with
  | nil => rfl
  | cons w tl ih => simp only [walkOfChain, Walk.length_cons, List.length_cons]; rw [ih]

private lemma walkOfChain_support (u : Fin 370) (l : List (Fin 370)) (v : Fin 370) (h) : (walkOfChain u l v h).support = u :: (l ++ [v]) := by
  induction l generalizing u with
  | nil => rfl
  | cons w tl ih => simp only [walkOfChain, Walk.support_cons, List.cons_append]; rw [ih]

private lemma walkOfChain_edges (u : Fin 370) (l : List (Fin 370)) (v : Fin 370) (h) : (walkOfChain u l v h).edges = chainEdges u l v := by
  induction l generalizing u with
  | nil => rfl
  | cons w tl ih => simp only [walkOfChain, Walk.edges_cons, chainEdges]; rw [ih]

private def c64Tail : List (Fin 370) := [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨7, by decide⟩, ⟨6, by decide⟩, ⟨5, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨11, by decide⟩, ⟨10, by decide⟩, ⟨8, by decide⟩, ⟨16, by decide⟩, ⟨17, by decide⟩, ⟨18, by decide⟩, ⟨21, by decide⟩, ⟨20, by decide⟩, ⟨15, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨29, by decide⟩, ⟨28, by decide⟩, ⟨27, by decide⟩, ⟨34, by decide⟩, ⟨35, by decide⟩, ⟨36, by decide⟩, ⟨33, by decide⟩, ⟨32, by decide⟩, ⟨31, by decide⟩, ⟨22, by decide⟩, ⟨38, by decide⟩, ⟨40, by decide⟩, ⟨39, by decide⟩, ⟨41, by decide⟩, ⟨44, by decide⟩, ⟨43, by decide⟩, ⟨42, by decide⟩, ⟨49, by decide⟩, ⟨50, by decide⟩, ⟨51, by decide⟩, ⟨48, by decide⟩, ⟨47, by decide⟩, ⟨45, by decide⟩, ⟨53, by decide⟩, ⟨54, by decide⟩, ⟨52, by decide⟩, ⟨60, by decide⟩, ⟨62, by decide⟩, ⟨61, by decide⟩, ⟨59, by decide⟩, ⟨68, by decide⟩, ⟨69, by decide⟩, ⟨67, by decide⟩, ⟨222, by decide⟩, ⟨224, by decide⟩, ⟨225, by decide⟩, ⟨223, by decide⟩, ⟨207, by decide⟩, ⟨216, by decide⟩, ⟨217, by decide⟩, ⟨215, by decide⟩]

private def c64Walk : deVallibusF5_370.Walk ⟨0, by decide⟩ ⟨0, by decide⟩ :=
  walkOfChain ⟨0, by decide⟩ c64Tail ⟨0, by decide⟩ (by decide)

theorem deVallibusF5_370_has_C64 : ∃ (u : Fin 370) (p : deVallibusF5_370.Walk u u), p.IsCycle ∧ p.length = 64 := by
  refine ⟨⟨0, by decide⟩, c64Walk, ?_, ?_⟩
  · have hlen : c64Walk.length = 64 := by simp [c64Walk, walkOfChain_length, c64Tail]
    have hsup : c64Walk.support = ⟨0, by decide⟩ :: (c64Tail ++ [⟨0, by decide⟩]) := walkOfChain_support _ _ _ _
    have hnodup_tail : c64Walk.support.tail.Nodup := by rw [hsup]; decide
    have hne : c64Walk ≠ .nil := by intro h; rw [h] at hlen; simp at hlen
    have hedges : c64Walk.edges.Nodup := by rw [c64Walk, walkOfChain_edges]; decide
    exact ⟨⟨⟨hedges⟩, hne⟩, hnodup_tail⟩
  · simp [c64Walk, walkOfChain_length, c64Tail]

/-! ## Section 6. Explicit `Z_5` Cyclic Shift Automorphism (`|Aut| ≥ 5`) -/

def shift74Fun (u : Fin 370) : Fin 370 := ⟨(u.val + 74) % 370, Nat.mod_lt _ (by decide)⟩
def unshift74Fun (u : Fin 370) : Fin 370 := ⟨(u.val + 296) % 370, Nat.mod_lt _ (by decide)⟩

def shift74Equiv : Fin 370 ≃ Fin 370 where
  toFun := shift74Fun
  invFun := unshift74Fun
  left_inv u := by ext; dsimp only [shift74Fun, unshift74Fun]; omega
  right_inv u := by ext; dsimp only [shift74Fun, unshift74Fun]; omega

private lemma shift74_preserves_dart : ∀ (u : Fin 370) (i : Fin 3), adjBool (shift74Fun u) (shift74Fun (rot u i)) = true := by decide
private lemma unshift74_preserves_dart : ∀ (u : Fin 370) (i : Fin 3), adjBool (unshift74Fun u) (unshift74Fun (rot u i)) = true := by decide

def deVallibusF5_370_shift_aut : deVallibusF5_370 ≃g deVallibusF5_370 where
  toEquiv := shift74Equiv
  map_rel_iff' := by
    intro a b
    constructor
    · intro h
      have h' : adjBool (shift74Fun a) (shift74Fun b) = true := h
      rcases (adjBool_eq_true_iff (shift74Fun a) (shift74Fun b)).mp h' with ⟨i, hi⟩
      have hu := unshift74_preserves_dart (shift74Fun a) i
      rw [hi] at hu
      have ha : unshift74Fun (shift74Fun a) = a := shift74Equiv.left_inv a
      have hb : unshift74Fun (shift74Fun b) = b := shift74Equiv.left_inv b
      rw [ha, hb] at hu
      exact hu
    · intro h
      rcases (adj_iff_exists_rot a b).mp h with ⟨i, rfl⟩
      exact shift74_preserves_dart a i

def shiftPow : Fin 5 → (deVallibusF5_370 ≃g deVallibusF5_370)
  | ⟨0, _⟩ => SimpleGraph.Iso.refl
  | ⟨1, _⟩ => deVallibusF5_370_shift_aut
  | ⟨2, _⟩ => deVallibusF5_370_shift_aut.trans deVallibusF5_370_shift_aut
  | ⟨3, _⟩ => (deVallibusF5_370_shift_aut.trans deVallibusF5_370_shift_aut).trans deVallibusF5_370_shift_aut
  | ⟨4, _⟩ => ((deVallibusF5_370_shift_aut.trans deVallibusF5_370_shift_aut).trans deVallibusF5_370_shift_aut).trans deVallibusF5_370_shift_aut

private lemma shiftPow_apply_zero (k : Fin 5) : (shiftPow k ⟨0, by decide⟩).val = 74 * k.val := by
  match k with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl
  | ⟨4, _⟩ => rfl

theorem deVallibusF5_370_aut_ge_5 : ∃ f : Fin 5 → (deVallibusF5_370 ≃g deVallibusF5_370), Function.Injective f := by
  refine ⟨shiftPow, ?_⟩
  intro a b hab
  have h0 : (shiftPow a ⟨0, by decide⟩).val = (shiftPow b ⟨0, by decide⟩).val := by
    exact congrArg (fun g => (g ⟨0, by decide⟩).val) hab
  rw [shiftPow_apply_zero a, shiftPow_apply_zero b] at h0
  exact Fin.ext (by omega)

end DeVallibusF5_370

-- Axiom audit of all main theorems:
#print axioms DeVallibusF5_370.deVallibusF5_370_cubic
#print axioms DeVallibusF5_370.deVallibusF5_370_card_edges
#print axioms DeVallibusF5_370.deVallibusF5_370_connected
#print axioms DeVallibusF5_370.deVallibusF5_370_no_C4
#print axioms DeVallibusF5_370.deVallibusF5_370_no_C8
#print axioms DeVallibusF5_370.deVallibusF5_370_no_C16
#print axioms DeVallibusF5_370.deVallibusF5_370_no_C32
#print axioms DeVallibusF5_370.deVallibusF5_370_no_forbidden_cycles
#print axioms DeVallibusF5_370.deVallibusF5_370_no_C4_C8_C16_C32
#print axioms DeVallibusF5_370.deVallibusF5_370_has_C64
#print axioms DeVallibusF5_370.deVallibusF5_370_aut_ge_5
