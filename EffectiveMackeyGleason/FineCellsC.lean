import EffectiveMackeyGleason.FineCellsBase

namespace EffectiveMackeyGleason.FineGrid

set_option maxHeartbeats 40000000

theorem rows512to528 : Segment 512 528 :=
  (join (join (join (join (single (j:=512) ⟨fineDigits 512, by decide +kernel⟩)
    (single (j:=513) ⟨fineDigits 513, by decide +kernel⟩))
    (join (single (j:=514) ⟨fineDigits 514, by decide +kernel⟩)
    (single (j:=515) ⟨fineDigits 515, by decide +kernel⟩)))
    (join (join (single (j:=516) ⟨fineDigits 516, by decide +kernel⟩)
    (single (j:=517) ⟨fineDigits 517, by decide +kernel⟩))
    (join (single (j:=518) ⟨fineDigits 518, by decide +kernel⟩)
    (single (j:=519) ⟨fineDigits 519, by decide +kernel⟩))))
    (join (join (join (single (j:=520) ⟨fineDigits 520, by decide +kernel⟩)
    (single (j:=521) ⟨fineDigits 521, by decide +kernel⟩))
    (join (single (j:=522) ⟨fineDigits 522, by decide +kernel⟩)
    (single (j:=523) ⟨fineDigits 523, by decide +kernel⟩)))
    (join (join (single (j:=524) ⟨fineDigits 524, by decide +kernel⟩)
    (single (j:=525) ⟨fineDigits 525, by decide +kernel⟩))
    (join (single (j:=526) ⟨fineDigits 526, by decide +kernel⟩)
    (single (j:=527) ⟨fineDigits 527, by decide +kernel⟩)))))

theorem rows528to544 : Segment 528 544 :=
  (join (join (join (join (single (j:=528) ⟨fineDigits 528, by decide +kernel⟩)
    (single (j:=529) ⟨fineDigits 529, by decide +kernel⟩))
    (join (single (j:=530) ⟨fineDigits 530, by decide +kernel⟩)
    (single (j:=531) ⟨fineDigits 531, by decide +kernel⟩)))
    (join (join (single (j:=532) ⟨fineDigits 532, by decide +kernel⟩)
    (single (j:=533) ⟨fineDigits 533, by decide +kernel⟩))
    (join (single (j:=534) ⟨fineDigits 534, by decide +kernel⟩)
    (single (j:=535) ⟨fineDigits 535, by decide +kernel⟩))))
    (join (join (join (single (j:=536) ⟨fineDigits 536, by decide +kernel⟩)
    (single (j:=537) ⟨fineDigits 537, by decide +kernel⟩))
    (join (single (j:=538) ⟨fineDigits 538, by decide +kernel⟩)
    (single (j:=539) ⟨fineDigits 539, by decide +kernel⟩)))
    (join (join (single (j:=540) ⟨fineDigits 540, by decide +kernel⟩)
    (single (j:=541) ⟨fineDigits 541, by decide +kernel⟩))
    (join (single (j:=542) ⟨fineDigits 542, by decide +kernel⟩)
    (single (j:=543) ⟨fineDigits 543, by decide +kernel⟩)))))

theorem rows512to544 : Segment 512 544 :=
  (join rows512to528 rows528to544)

theorem rows544to560 : Segment 544 560 :=
  (join (join (join (join (single (j:=544) ⟨fineDigits 544, by decide +kernel⟩)
    (single (j:=545) ⟨fineDigits 545, by decide +kernel⟩))
    (join (single (j:=546) ⟨fineDigits 546, by decide +kernel⟩)
    (single (j:=547) ⟨fineDigits 547, by decide +kernel⟩)))
    (join (join (single (j:=548) ⟨fineDigits 548, by decide +kernel⟩)
    (single (j:=549) ⟨fineDigits 549, by decide +kernel⟩))
    (join (single (j:=550) ⟨fineDigits 550, by decide +kernel⟩)
    (single (j:=551) ⟨fineDigits 551, by decide +kernel⟩))))
    (join (join (join (single (j:=552) ⟨fineDigits 552, by decide +kernel⟩)
    (single (j:=553) ⟨fineDigits 553, by decide +kernel⟩))
    (join (single (j:=554) ⟨fineDigits 554, by decide +kernel⟩)
    (single (j:=555) ⟨fineDigits 555, by decide +kernel⟩)))
    (join (join (single (j:=556) ⟨fineDigits 556, by decide +kernel⟩)
    (single (j:=557) ⟨fineDigits 557, by decide +kernel⟩))
    (join (single (j:=558) ⟨fineDigits 558, by decide +kernel⟩)
    (single (j:=559) ⟨fineDigits 559, by decide +kernel⟩)))))

theorem rows560to576 : Segment 560 576 :=
  (join (join (join (join (single (j:=560) ⟨fineDigits 560, by decide +kernel⟩)
    (single (j:=561) ⟨fineDigits 561, by decide +kernel⟩))
    (join (single (j:=562) ⟨fineDigits 562, by decide +kernel⟩)
    (single (j:=563) ⟨fineDigits 563, by decide +kernel⟩)))
    (join (join (single (j:=564) ⟨fineDigits 564, by decide +kernel⟩)
    (single (j:=565) ⟨fineDigits 565, by decide +kernel⟩))
    (join (single (j:=566) ⟨fineDigits 566, by decide +kernel⟩)
    (single (j:=567) ⟨fineDigits 567, by decide +kernel⟩))))
    (join (join (join (single (j:=568) ⟨fineDigits 568, by decide +kernel⟩)
    (single (j:=569) ⟨fineDigits 569, by decide +kernel⟩))
    (join (single (j:=570) ⟨fineDigits 570, by decide +kernel⟩)
    (single (j:=571) ⟨fineDigits 571, by decide +kernel⟩)))
    (join (join (single (j:=572) ⟨fineDigits 572, by decide +kernel⟩)
    (single (j:=573) ⟨fineDigits 573, by decide +kernel⟩))
    (join (single (j:=574) ⟨fineDigits 574, by decide +kernel⟩)
    (single (j:=575) ⟨fineDigits 575, by decide +kernel⟩)))))

theorem rows544to576 : Segment 544 576 :=
  (join rows544to560 rows560to576)

theorem rows512to576 : Segment 512 576 :=
  (join rows512to544 rows544to576)

theorem rows576to592 : Segment 576 592 :=
  (join (join (join (join (single (j:=576) ⟨fineDigits 576, by decide +kernel⟩)
    (single (j:=577) ⟨fineDigits 577, by decide +kernel⟩))
    (join (single (j:=578) ⟨fineDigits 578, by decide +kernel⟩)
    (single (j:=579) ⟨fineDigits 579, by decide +kernel⟩)))
    (join (join (single (j:=580) ⟨fineDigits 580, by decide +kernel⟩)
    (single (j:=581) ⟨fineDigits 581, by decide +kernel⟩))
    (join (single (j:=582) ⟨fineDigits 582, by decide +kernel⟩)
    (single (j:=583) ⟨fineDigits 583, by decide +kernel⟩))))
    (join (join (join (single (j:=584) ⟨fineDigits 584, by decide +kernel⟩)
    (single (j:=585) ⟨fineDigits 585, by decide +kernel⟩))
    (join (single (j:=586) ⟨fineDigits 586, by decide +kernel⟩)
    (single (j:=587) ⟨fineDigits 587, by decide +kernel⟩)))
    (join (join (single (j:=588) ⟨fineDigits 588, by decide +kernel⟩)
    (single (j:=589) ⟨fineDigits 589, by decide +kernel⟩))
    (join (single (j:=590) ⟨fineDigits 590, by decide +kernel⟩)
    (single (j:=591) ⟨fineDigits 591, by decide +kernel⟩)))))

theorem rows592to608 : Segment 592 608 :=
  (join (join (join (join (single (j:=592) ⟨fineDigits 592, by decide +kernel⟩)
    (single (j:=593) ⟨fineDigits 593, by decide +kernel⟩))
    (join (single (j:=594) ⟨fineDigits 594, by decide +kernel⟩)
    (single (j:=595) ⟨fineDigits 595, by decide +kernel⟩)))
    (join (join (single (j:=596) ⟨fineDigits 596, by decide +kernel⟩)
    (single (j:=597) ⟨fineDigits 597, by decide +kernel⟩))
    (join (single (j:=598) ⟨fineDigits 598, by decide +kernel⟩)
    (single (j:=599) ⟨fineDigits 599, by decide +kernel⟩))))
    (join (join (join (single (j:=600) ⟨fineDigits 600, by decide +kernel⟩)
    (single (j:=601) ⟨fineDigits 601, by decide +kernel⟩))
    (join (single (j:=602) ⟨fineDigits 602, by decide +kernel⟩)
    (single (j:=603) ⟨fineDigits 603, by decide +kernel⟩)))
    (join (join (single (j:=604) ⟨fineDigits 604, by decide +kernel⟩)
    (single (j:=605) ⟨fineDigits 605, by decide +kernel⟩))
    (join (single (j:=606) ⟨fineDigits 606, by decide +kernel⟩)
    (single (j:=607) ⟨fineDigits 607, by decide +kernel⟩)))))

theorem rows576to608 : Segment 576 608 :=
  (join rows576to592 rows592to608)

theorem rows608to624 : Segment 608 624 :=
  (join (join (join (join (single (j:=608) ⟨fineDigits 608, by decide +kernel⟩)
    (single (j:=609) ⟨fineDigits 609, by decide +kernel⟩))
    (join (single (j:=610) ⟨fineDigits 610, by decide +kernel⟩)
    (single (j:=611) ⟨fineDigits 611, by decide +kernel⟩)))
    (join (join (single (j:=612) ⟨fineDigits 612, by decide +kernel⟩)
    (single (j:=613) ⟨fineDigits 613, by decide +kernel⟩))
    (join (single (j:=614) ⟨fineDigits 614, by decide +kernel⟩)
    (single (j:=615) ⟨fineDigits 615, by decide +kernel⟩))))
    (join (join (join (single (j:=616) ⟨fineDigits 616, by decide +kernel⟩)
    (single (j:=617) ⟨fineDigits 617, by decide +kernel⟩))
    (join (single (j:=618) ⟨fineDigits 618, by decide +kernel⟩)
    (single (j:=619) ⟨fineDigits 619, by decide +kernel⟩)))
    (join (join (single (j:=620) ⟨fineDigits 620, by decide +kernel⟩)
    (single (j:=621) ⟨fineDigits 621, by decide +kernel⟩))
    (join (single (j:=622) ⟨fineDigits 622, by decide +kernel⟩)
    (single (j:=623) ⟨fineDigits 623, by decide +kernel⟩)))))

theorem rows624to640 : Segment 624 640 :=
  (join (join (join (join (single (j:=624) ⟨fineDigits 624, by decide +kernel⟩)
    (single (j:=625) ⟨fineDigits 625, by decide +kernel⟩))
    (join (single (j:=626) ⟨fineDigits 626, by decide +kernel⟩)
    (single (j:=627) ⟨fineDigits 627, by decide +kernel⟩)))
    (join (join (single (j:=628) ⟨fineDigits 628, by decide +kernel⟩)
    (single (j:=629) ⟨fineDigits 629, by decide +kernel⟩))
    (join (single (j:=630) ⟨fineDigits 630, by decide +kernel⟩)
    (single (j:=631) ⟨fineDigits 631, by decide +kernel⟩))))
    (join (join (join (single (j:=632) ⟨fineDigits 632, by decide +kernel⟩)
    (single (j:=633) ⟨fineDigits 633, by decide +kernel⟩))
    (join (single (j:=634) ⟨fineDigits 634, by decide +kernel⟩)
    (single (j:=635) ⟨fineDigits 635, by decide +kernel⟩)))
    (join (join (single (j:=636) ⟨fineDigits 636, by decide +kernel⟩)
    (single (j:=637) ⟨fineDigits 637, by decide +kernel⟩))
    (join (single (j:=638) ⟨fineDigits 638, by decide +kernel⟩)
    (single (j:=639) ⟨fineDigits 639, by decide +kernel⟩)))))

theorem rows608to640 : Segment 608 640 :=
  (join rows608to624 rows624to640)

theorem rows576to640 : Segment 576 640 :=
  (join rows576to608 rows608to640)

theorem rows512to640 : Segment 512 640 :=
  (join rows512to576 rows576to640)

theorem rows640to656 : Segment 640 656 :=
  (join (join (join (join (single (j:=640) ⟨fineDigits 640, by decide +kernel⟩)
    (single (j:=641) ⟨fineDigits 641, by decide +kernel⟩))
    (join (single (j:=642) ⟨fineDigits 642, by decide +kernel⟩)
    (single (j:=643) ⟨fineDigits 643, by decide +kernel⟩)))
    (join (join (single (j:=644) ⟨fineDigits 644, by decide +kernel⟩)
    (single (j:=645) ⟨fineDigits 645, by decide +kernel⟩))
    (join (single (j:=646) ⟨fineDigits 646, by decide +kernel⟩)
    (single (j:=647) ⟨fineDigits 647, by decide +kernel⟩))))
    (join (join (join (single (j:=648) ⟨fineDigits 648, by decide +kernel⟩)
    (single (j:=649) ⟨fineDigits 649, by decide +kernel⟩))
    (join (single (j:=650) ⟨fineDigits 650, by decide +kernel⟩)
    (single (j:=651) ⟨fineDigits 651, by decide +kernel⟩)))
    (join (join (single (j:=652) ⟨fineDigits 652, by decide +kernel⟩)
    (single (j:=653) ⟨fineDigits 653, by decide +kernel⟩))
    (join (single (j:=654) ⟨fineDigits 654, by decide +kernel⟩)
    (single (j:=655) ⟨fineDigits 655, by decide +kernel⟩)))))

theorem rows656to672 : Segment 656 672 :=
  (join (join (join (join (single (j:=656) ⟨fineDigits 656, by decide +kernel⟩)
    (single (j:=657) ⟨fineDigits 657, by decide +kernel⟩))
    (join (single (j:=658) ⟨fineDigits 658, by decide +kernel⟩)
    (single (j:=659) ⟨fineDigits 659, by decide +kernel⟩)))
    (join (join (single (j:=660) ⟨fineDigits 660, by decide +kernel⟩)
    (single (j:=661) ⟨fineDigits 661, by decide +kernel⟩))
    (join (single (j:=662) ⟨fineDigits 662, by decide +kernel⟩)
    (single (j:=663) ⟨fineDigits 663, by decide +kernel⟩))))
    (join (join (join (single (j:=664) ⟨fineDigits 664, by decide +kernel⟩)
    (single (j:=665) ⟨fineDigits 665, by decide +kernel⟩))
    (join (single (j:=666) ⟨fineDigits 666, by decide +kernel⟩)
    (single (j:=667) ⟨fineDigits 667, by decide +kernel⟩)))
    (join (join (single (j:=668) ⟨fineDigits 668, by decide +kernel⟩)
    (single (j:=669) ⟨fineDigits 669, by decide +kernel⟩))
    (join (single (j:=670) ⟨fineDigits 670, by decide +kernel⟩)
    (single (j:=671) ⟨fineDigits 671, by decide +kernel⟩)))))

theorem rows640to672 : Segment 640 672 :=
  (join rows640to656 rows656to672)

theorem rows672to688 : Segment 672 688 :=
  (join (join (join (join (single (j:=672) ⟨fineDigits 672, by decide +kernel⟩)
    (single (j:=673) ⟨fineDigits 673, by decide +kernel⟩))
    (join (single (j:=674) ⟨fineDigits 674, by decide +kernel⟩)
    (single (j:=675) ⟨fineDigits 675, by decide +kernel⟩)))
    (join (join (single (j:=676) ⟨fineDigits 676, by decide +kernel⟩)
    (single (j:=677) ⟨fineDigits 677, by decide +kernel⟩))
    (join (single (j:=678) ⟨fineDigits 678, by decide +kernel⟩)
    (single (j:=679) ⟨fineDigits 679, by decide +kernel⟩))))
    (join (join (join (single (j:=680) ⟨fineDigits 680, by decide +kernel⟩)
    (single (j:=681) ⟨fineDigits 681, by decide +kernel⟩))
    (join (single (j:=682) ⟨fineDigits 682, by decide +kernel⟩)
    (single (j:=683) ⟨fineDigits 683, by decide +kernel⟩)))
    (join (join (single (j:=684) ⟨fineDigits 684, by decide +kernel⟩)
    (single (j:=685) ⟨fineDigits 685, by decide +kernel⟩))
    (join (single (j:=686) ⟨fineDigits 686, by decide +kernel⟩)
    (single (j:=687) ⟨fineDigits 687, by decide +kernel⟩)))))

theorem rows688to704 : Segment 688 704 :=
  (join (join (join (join (single (j:=688) ⟨fineDigits 688, by decide +kernel⟩)
    (single (j:=689) ⟨fineDigits 689, by decide +kernel⟩))
    (join (single (j:=690) ⟨fineDigits 690, by decide +kernel⟩)
    (single (j:=691) ⟨fineDigits 691, by decide +kernel⟩)))
    (join (join (single (j:=692) ⟨fineDigits 692, by decide +kernel⟩)
    (single (j:=693) ⟨fineDigits 693, by decide +kernel⟩))
    (join (single (j:=694) ⟨fineDigits 694, by decide +kernel⟩)
    (single (j:=695) ⟨fineDigits 695, by decide +kernel⟩))))
    (join (join (join (single (j:=696) ⟨fineDigits 696, by decide +kernel⟩)
    (single (j:=697) ⟨fineDigits 697, by decide +kernel⟩))
    (join (single (j:=698) ⟨fineDigits 698, by decide +kernel⟩)
    (single (j:=699) ⟨fineDigits 699, by decide +kernel⟩)))
    (join (join (single (j:=700) ⟨fineDigits 700, by decide +kernel⟩)
    (single (j:=701) ⟨fineDigits 701, by decide +kernel⟩))
    (join (single (j:=702) ⟨fineDigits 702, by decide +kernel⟩)
    (single (j:=703) ⟨fineDigits 703, by decide +kernel⟩)))))

theorem rows672to704 : Segment 672 704 :=
  (join rows672to688 rows688to704)

theorem rows640to704 : Segment 640 704 :=
  (join rows640to672 rows672to704)

theorem rows704to720 : Segment 704 720 :=
  (join (join (join (join (single (j:=704) ⟨fineDigits 704, by decide +kernel⟩)
    (single (j:=705) ⟨fineDigits 705, by decide +kernel⟩))
    (join (single (j:=706) ⟨fineDigits 706, by decide +kernel⟩)
    (single (j:=707) ⟨fineDigits 707, by decide +kernel⟩)))
    (join (join (single (j:=708) ⟨fineDigits 708, by decide +kernel⟩)
    (single (j:=709) ⟨fineDigits 709, by decide +kernel⟩))
    (join (single (j:=710) ⟨fineDigits 710, by decide +kernel⟩)
    (single (j:=711) ⟨fineDigits 711, by decide +kernel⟩))))
    (join (join (join (single (j:=712) ⟨fineDigits 712, by decide +kernel⟩)
    (single (j:=713) ⟨fineDigits 713, by decide +kernel⟩))
    (join (single (j:=714) ⟨fineDigits 714, by decide +kernel⟩)
    (single (j:=715) ⟨fineDigits 715, by decide +kernel⟩)))
    (join (join (single (j:=716) ⟨fineDigits 716, by decide +kernel⟩)
    (single (j:=717) ⟨fineDigits 717, by decide +kernel⟩))
    (join (single (j:=718) ⟨fineDigits 718, by decide +kernel⟩)
    (single (j:=719) ⟨fineDigits 719, by decide +kernel⟩)))))

theorem rows720to736 : Segment 720 736 :=
  (join (join (join (join (single (j:=720) ⟨fineDigits 720, by decide +kernel⟩)
    (single (j:=721) ⟨fineDigits 721, by decide +kernel⟩))
    (join (single (j:=722) ⟨fineDigits 722, by decide +kernel⟩)
    (single (j:=723) ⟨fineDigits 723, by decide +kernel⟩)))
    (join (join (single (j:=724) ⟨fineDigits 724, by decide +kernel⟩)
    (single (j:=725) ⟨fineDigits 725, by decide +kernel⟩))
    (join (single (j:=726) ⟨fineDigits 726, by decide +kernel⟩)
    (single (j:=727) ⟨fineDigits 727, by decide +kernel⟩))))
    (join (join (join (single (j:=728) ⟨fineDigits 728, by decide +kernel⟩)
    (single (j:=729) ⟨fineDigits 729, by decide +kernel⟩))
    (join (single (j:=730) ⟨fineDigits 730, by decide +kernel⟩)
    (single (j:=731) ⟨fineDigits 731, by decide +kernel⟩)))
    (join (join (single (j:=732) ⟨fineDigits 732, by decide +kernel⟩)
    (single (j:=733) ⟨fineDigits 733, by decide +kernel⟩))
    (join (single (j:=734) ⟨fineDigits 734, by decide +kernel⟩)
    (single (j:=735) ⟨fineDigits 735, by decide +kernel⟩)))))

theorem rows704to736 : Segment 704 736 :=
  (join rows704to720 rows720to736)

theorem rows736to752 : Segment 736 752 :=
  (join (join (join (join (single (j:=736) ⟨fineDigits 736, by decide +kernel⟩)
    (single (j:=737) ⟨fineDigits 737, by decide +kernel⟩))
    (join (single (j:=738) ⟨fineDigits 738, by decide +kernel⟩)
    (single (j:=739) ⟨fineDigits 739, by decide +kernel⟩)))
    (join (join (single (j:=740) ⟨fineDigits 740, by decide +kernel⟩)
    (single (j:=741) ⟨fineDigits 741, by decide +kernel⟩))
    (join (single (j:=742) ⟨fineDigits 742, by decide +kernel⟩)
    (single (j:=743) ⟨fineDigits 743, by decide +kernel⟩))))
    (join (join (join (single (j:=744) ⟨fineDigits 744, by decide +kernel⟩)
    (single (j:=745) ⟨fineDigits 745, by decide +kernel⟩))
    (join (single (j:=746) ⟨fineDigits 746, by decide +kernel⟩)
    (single (j:=747) ⟨fineDigits 747, by decide +kernel⟩)))
    (join (join (single (j:=748) ⟨fineDigits 748, by decide +kernel⟩)
    (single (j:=749) ⟨fineDigits 749, by decide +kernel⟩))
    (join (single (j:=750) ⟨fineDigits 750, by decide +kernel⟩)
    (single (j:=751) ⟨fineDigits 751, by decide +kernel⟩)))))

theorem rows752to768 : Segment 752 768 :=
  (join (join (join (join (single (j:=752) ⟨fineDigits 752, by decide +kernel⟩)
    (single (j:=753) ⟨fineDigits 753, by decide +kernel⟩))
    (join (single (j:=754) ⟨fineDigits 754, by decide +kernel⟩)
    (single (j:=755) ⟨fineDigits 755, by decide +kernel⟩)))
    (join (join (single (j:=756) ⟨fineDigits 756, by decide +kernel⟩)
    (single (j:=757) ⟨fineDigits 757, by decide +kernel⟩))
    (join (single (j:=758) ⟨fineDigits 758, by decide +kernel⟩)
    (single (j:=759) ⟨fineDigits 759, by decide +kernel⟩))))
    (join (join (join (single (j:=760) ⟨fineDigits 760, by decide +kernel⟩)
    (single (j:=761) ⟨fineDigits 761, by decide +kernel⟩))
    (join (single (j:=762) ⟨fineDigits 762, by decide +kernel⟩)
    (single (j:=763) ⟨fineDigits 763, by decide +kernel⟩)))
    (join (join (single (j:=764) ⟨fineDigits 764, by decide +kernel⟩)
    (single (j:=765) ⟨fineDigits 765, by decide +kernel⟩))
    (join (single (j:=766) ⟨fineDigits 766, by decide +kernel⟩)
    (single (j:=767) ⟨fineDigits 767, by decide +kernel⟩)))))

theorem rows736to768 : Segment 736 768 :=
  (join rows736to752 rows752to768)

theorem rows704to768 : Segment 704 768 :=
  (join rows704to736 rows736to768)

theorem rows640to768 : Segment 640 768 :=
  (join rows640to704 rows704to768)

theorem rows512to768 : Segment 512 768 :=
  (join rows512to640 rows640to768)

end EffectiveMackeyGleason.FineGrid
