import unittest
from datetime import datetime

from vCardTra import format_ics, parse_vcard


class CalendarTest(unittest.TestCase):
    def test_unknown_leap_day_and_known_birthday(self):
        contact = parse_vcard(
            "BEGIN:VCARD\nVERSION:4.0\nFN:Example\nBDAY:--0229\n"
            "ANNIVERSARY:20201231\nEND:VCARD"
        )
        calendar, skipped = format_ics([contact])
        self.assertEqual(skipped, 0)
        starts = [datetime.strptime(line.split(":")[1], "%Y%m%d")
                  for line in calendar.splitlines() if line.startswith("DTSTART")]
        self.assertEqual(starts, [datetime(2000, 2, 29), datetime(2020, 12, 31)])
        self.assertIn("year unknown", calendar)
        self.assertNotIn("DTEND", calendar)
